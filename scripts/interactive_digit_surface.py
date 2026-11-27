#!/usr/bin/env python3
"""Write an offline, interactive 3D view of the odd-prime digit series on the unit disk.

Run from the project root with NumPy and Matplotlib installed. The surface reuses the samples
of plot_digit_surface.surface_samples(): height is ln|F(z)| and colour is arg F(z) on
Matplotlib's twilight_shifted map. The mesh keeps a subset of the sampled rings and every
m-th sampled angle, so each mesh vertex is an original sample, not an average. A vertex where
F vanishes, or is not finite, is left out with its triangles; the centre z = 0 is never drawn.
The page is a single HTML file using WebGL 2 with no external resources.
"""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5, OpenAI Codex

import argparse
import base64
import json
from pathlib import Path

from matplotlib import colormaps
import numpy as np

from plot_digit_series import cutoff
from plot_digit_surface import surface_samples
from rho import first_primes

TEMPLATE = Path(__file__).with_name("interactive_digit_surface.html")
MISSING = 0xFFFF
COLOURS = 256


def select(values, rings, angles):
    """Return evenly spread ring indices, always keeping the innermost and outermost rings."""
    total_rings, total_angles = values.shape
    rings = total_rings if rings is None else rings
    angles = total_angles if angles is None else angles
    if not 2 <= rings <= total_rings or not 3 <= angles <= total_angles:
        raise ValueError(f"choose 2–{total_rings} rings and 3–{total_angles} angles")
    if total_angles % angles:
        raise ValueError(f"{angles} mesh angles must divide the {total_angles} sampled angles")
    rows = np.unique(np.rint(np.linspace(0, total_rings - 1, rings)).astype(int))
    return rows, total_angles // angles


def encode(values):
    """Quantise ln|F| to 16 bits (MISSING marks a zero) and arg F to 16 cyclic bits."""
    with np.errstate(divide="ignore", invalid="ignore"):
        heights = np.log(np.abs(values))
    finite = np.isfinite(heights)
    low, high = float(heights[finite].min()), float(heights[finite].max())
    hq = np.full(values.shape, MISSING, dtype="<u2")
    hq[finite] = np.rint((heights[finite] - low) / (high - low) * (MISSING - 1))
    pq = np.zeros(values.shape, dtype="<u2")
    turns = (np.angle(values[finite]) + np.pi) / (2 * np.pi)
    pq[finite] = np.rint(turns * 65536).astype(np.int64) % 65536
    return hq, pq, low, high


def decode(hq, pq, low, high):
    """Invert encode exactly as the page does."""
    heights = np.where(hq == MISSING, np.nan, low + hq * ((high - low) / (MISSING - 1)))
    return heights, pq * (2 * np.pi / 65536) - np.pi


def check_encoding(values, hq, pq, low, high):
    """Return the largest height and circular phase errors of the quantised mesh."""
    heights, phases = decode(hq, pq, low, high)
    with np.errstate(divide="ignore", invalid="ignore"):
        exact = np.log(np.abs(values))
    finite = np.isfinite(exact)
    if not np.array_equal(finite, np.isfinite(heights)):
        raise AssertionError("missing vertices differ from the zeros of the samples")
    height_error = float(np.max(np.abs(heights[finite] - exact[finite])))
    phase_error = float(np.max(np.abs(np.angle(np.exp(1j * (phases - np.angle(values)))[finite]))))
    return height_error, phase_error


def check_series(radii, values, rows, step, tolerance=1e-10):
    """Compare mesh vertices with F(r exp(2πik/angles)) summed directly from the primes."""
    total_angles = values.shape[1]
    picks = [(rows[i], (c * step * 37) % total_angles)
             for i in (0, len(rows) // 3, 2 * len(rows) // 3, len(rows) - 1)
             for c in (0, 1, total_angles // (4 * step), total_angles // step - 1)]
    terms = cutoff(float(radii[max(j for j, _ in picks)]), tolerance)
    digits = np.array([p % 4 == 3 for p in first_primes(terms + 1)[1:]], dtype=float)
    worst = 0.0
    for j, k in picks:
        z = radii[j] * np.exp(2j * np.pi * k / total_angles)
        n = cutoff(float(radii[j]), tolerance)
        direct = np.polyval(np.append(digits[:n][::-1], 0.0), z)
        worst = max(worst, abs(direct - values[j, k]) / max(1.0, abs(direct)))
    return worst, len(picks)


def build(output, rings, angles):
    radii, values = surface_samples()
    radii = np.asarray(radii, dtype=float)
    rows, step = select(values, rings, angles)
    mesh = values[rows][:, ::step]
    hq, pq, low, high = encode(mesh)
    height_error, phase_error = check_encoding(mesh, hq, pq, low, high)
    series_error, probes = check_series(radii, values, rows, step)
    if series_error > 1e-6:
        raise AssertionError(f"samples disagree with the direct series: {series_error:.3g}")
    table = colormaps["twilight_shifted"]((np.arange(COLOURS) + 0.5) / COLOURS)
    payload = {
        "radii": radii[rows].tolist(),
        "rows": rows.tolist(),
        "angles": int(values.shape[1]),
        "sampledRings": int(values.shape[0]),
        "step": int(step),
        "columns": int(values.shape[1] // step),
        "low": low,
        "high": high,
        "missing": int(np.count_nonzero(hq == MISSING)),
        "heightError": height_error,
        "data": base64.b64encode(hq.tobytes() + pq.tobytes()).decode("ascii"),
        "colours": "".join(f"{round(255 * c):02x}" for rgb in table[:, :3] for c in rgb),
    }
    page = TEMPLATE.read_text(encoding="utf-8")
    if page.count("/*DATA*/null") != 1:
        raise ValueError("template must contain exactly one /*DATA*/null placeholder")
    page = page.replace("/*DATA*/null", json.dumps(payload, separators=(",", ":")).replace("</", "<\\/"))
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(page, encoding="utf-8")
    return {
        "mesh": f"{len(rows)} rings x {payload['columns']} angles",
        "samples": f"{values.shape[0]} rings x {values.shape[1]} angles",
        "radii": f"{radii[rows][0]:.6g} to {radii[rows][-1]:.6g}",
        "ln|F| range": f"{low:.6g} to {high:.6g}",
        "missing vertices": payload["missing"],
        "max height quantisation error": f"{height_error:.3g}",
        "max phase quantisation error": f"{phase_error:.3g} rad",
        "max relative error against direct series": f"{series_error:.3g} at {probes} vertices",
        "bytes": output.stat().st_size,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path("research/figures/digit-series-surface.html"))
    parser.add_argument("--rings", type=int, help="mesh rings kept from the samples (default all)")
    parser.add_argument("--angles", type=int,
                        help="mesh angles, dividing the sampled angle count (default all)")
    args = parser.parse_args()
    for key, value in build(args.output, args.rings, args.angles).items():
        print(f"{key}: {value}")
