#!/usr/bin/env python3
"""Plot ln|F(z)| over the unit disk, coloring the surface by phase in radians."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import argparse
from pathlib import Path

from plot_digit_series import first_primes, cutoff, sample_ring
import matplotlib.pyplot as plt
from matplotlib import colors
import numpy as np


def surface_samples():
    """Complex samples at angles 2πk/K, with extra radial resolution near the boundary."""
    radii = np.r_[np.linspace(.0025, .95, 110), 1 - np.geomspace(.05, .0005, 42)[1:]]
    tolerance = 1e-10
    digits = [p % 4 == 3 for p in first_primes(cutoff(radii[-1], tolerance) + 1)[1:]]
    bits = np.asarray(digits, dtype=float)
    return radii, np.stack([sample_ring(r, 768, bits, tolerance) for r in radii])


def render(output):
    radii, values = surface_samples()
    # Repeat the first angular column so the mesh closes at 2π.
    values = np.column_stack((values, values[:, 0]))
    angles = np.linspace(0, 2 * np.pi, values.shape[1])
    x = radii[:, None] * np.cos(angles)
    y = radii[:, None] * np.sin(angles)
    mag = np.abs(values)
    z = np.full_like(mag, np.nan)
    np.log(mag, out=z, where=mag > 0)
    # Interpolate unit phasors around each face; direct interpolation of angles would
    # assign phase zero to a face whose corners straddle the -π/+π branch cut.
    unit = np.divide(values, mag, out=np.zeros_like(values), where=mag > 0)
    phase = np.angle(unit[:-1, :-1] + unit[1:, :-1] + unit[:-1, 1:] + unit[1:, 1:])
    cmap = plt.get_cmap("twilight_shifted")
    norm = colors.Normalize(-np.pi, np.pi)
    bg = "#faf9f5"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11})
    fig = plt.figure(figsize=(10.8, 8.3), facecolor=bg)
    fig.text(.075, .932, "The prime-residue generating function", fontsize=23)
    fig.text(.075, .881, r"Height  $\ln |F(z)|$     •     Color  $\arg F(z)$     •     $|z|<1$",
             fontsize=15, color="#3e474e")
    ax = fig.add_axes([.035, .120, .91, .73], projection="3d", facecolor=bg)
    ax.set_proj_type("ortho")
    ax.view_init(elev=39, azim=-56)
    ax.set_box_aspect((1, 1, .75), zoom=1.00)
    ax.plot_surface(x, y, z, rstride=1, cstride=1, facecolors=cmap(norm(phase)),
                    shade=False, linewidth=0, antialiased=False)
    # Sparse meridians and parallels make the surface orientation legible without altering hue.
    ax.plot_wireframe(x, y, z, rstride=19, cstride=48, color=(.12, .10, .16, .19), linewidth=.35)
    ax.set(xlabel=r"Re $z$", ylabel=r"Im $z$", zlabel=r"$\ln |F(z)|$",
           xlim=(-1, 1), ylim=(-1, 1))
    ax.set_xticks([-1, -.5, 0, .5, 1])
    ax.set_yticks([-1, -.5, 0, .5, 1])
    ax.set_zticks(np.arange(-6, 8, 2))
    ax.tick_params(labelsize=9, pad=1)
    ax.set_xticklabels(["−1", "−.5", "0", ".5", "1"])
    ax.set_yticklabels(["−1", "−.5", "0", ".5", "1"])
    for axis in (ax.xaxis, ax.yaxis, ax.zaxis):
        axis.set_pane_color((.96, .955, .94, 1))
        axis._axinfo["grid"].update(color=(.67, .68, .68, .45), linewidth=.55)
    bar_ax = fig.add_axes([.28, .094, .43, .016])
    bar = fig.colorbar(plt.cm.ScalarMappable(norm=norm, cmap=cmap), cax=bar_ax,
                       orientation="horizontal", ticks=np.linspace(-np.pi, np.pi, 5))
    bar.ax.set_xticklabels([r"$-\pi$", r"$-\pi/2$", "0", r"$\pi/2$", r"$\pi$"])
    bar.outline.set_visible(False)
    bar.ax.tick_params(length=2, labelsize=10)
    fig.text(.075, .025, "Sampled radii 0.0025–0.9995. At the central zero, the height tends to −∞."
             " The unit circle is excluded.", fontsize=10, color="#454b50")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=170, facecolor=bg)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("research/figures/digit-series-surface.png"))
    render(parser.parse_args().output)
