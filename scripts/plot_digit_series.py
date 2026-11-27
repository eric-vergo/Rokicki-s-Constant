#!/usr/bin/env python3
"""Plot the magnitude and phase of the odd-prime digit series on the unit disk.

Run from the project root with NumPy and Matplotlib installed. Each polar cell shows the
complex value sampled at its center. The last radial cell ends at, and excludes, radius one.
"""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import argparse
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import colors
import numpy as np

from rho import first_primes


def cutoff(radius, tolerance):
    """Choose N with radius**(N+1)/(1-radius) below tolerance, with a safety margin."""
    return max(1, math.ceil(math.log(0.5 * tolerance * (1 - radius)) / math.log(radius)))


def sample_ring(radius, angles, bits, tolerance):
    """Evaluate at radius*exp(2πij/angles) using the positive-sign discrete Fourier sum."""
    n = cutoff(radius, tolerance)
    if n > len(bits):
        raise ValueError("insufficient prime coefficients for the requested radius")
    powers = np.arange(1, n + 1)
    # Equal exponents modulo 'angles' have identical phase at every sample on this ring.
    coeff = np.bincount(powers % angles, weights=bits[:n] * radius**powers, minlength=angles)
    return np.fft.ifft(coeff) * angles


def render(output):
    rings, angles, pixels = 1024, 8192, 1201
    tolerance = 1e-9
    radii = (np.arange(rings) + 0.5) / rings
    n = cutoff(radii[-1], tolerance)
    bits = np.array([p % 4 == 3 for p in first_primes(n + 1)[1:]], dtype=float)
    # Convert the polar samples to a Cartesian image without interpolating wrapped phases.
    ticks = (np.arange(pixels) + 0.5) * 2 / pixels - 1
    x, y = np.meshgrid(ticks, ticks)
    radius = np.hypot(x, y)
    inside = radius < 1
    row = np.minimum((radius[inside] * rings).astype(int), rings - 1)
    col = np.rint(np.arctan2(y[inside], x[inside]) * angles / (2 * np.pi)).astype(int) % angles
    grid = np.empty((rings, angles), dtype=complex)
    for j, r in enumerate(radii):
        grid[j] = sample_ring(r, angles, bits, tolerance)
    values = np.full(radius.shape, np.nan + 1j * np.nan)
    values[inside] = grid[row, col]
    values[pixels // 2, pixels // 2] = 0
    phase = np.angle(values)
    phase[pixels // 2, pixels // 2] = np.nan

    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11, "axes.unicode_minus": True})
    fig = plt.figure(figsize=(12, 7.55), facecolor="#faf9f5")
    fig.text(.075, .956, "The prime-residue generating function", fontsize=25, fontweight="medium")
    fig.text(.075, .902, r"$F(z)=\sum_{n\geq 1} d_nz^n$     •     "
             r"$d_n=1$ when the $n$th odd prime is $3$ modulo $4$, and $0$ otherwise.",
             fontsize=13, color="#3f464a")
    magnitude = np.abs(values)
    vmax = float(np.nanmax(magnitude))
    panels = [
        ("Magnitude", r"$|F(z)|$", magnitude, "magma",
         colors.AsinhNorm(linear_width=.05, vmin=0, vmax=vmax), [0, .25, 1, 5, 25, 100, 500]),
        ("Phase", r"$\arg F(z)$", phase, "twilight_shifted",
         colors.Normalize(-np.pi, np.pi), np.linspace(-np.pi, np.pi, 5)),
    ]
    for i, (name, label, data, cmap, norm, marks) in enumerate(panels):
        left = .077 + .485 * i
        ax = fig.add_axes([left, .224, .377, .60], facecolor=fig.get_facecolor())
        ax.set_title(name + "   " + label, fontsize=15, loc="left", pad=9)
        im = ax.imshow(data, extent=[-1, 1, -1, 1], origin="lower", interpolation="nearest",
                       cmap=cmap, norm=norm)
        ax.add_patch(plt.Circle((0, 0), 1, fill=False, edgecolor="#8f9698", linewidth=.55))
        ax.set(xlim=(-1.025, 1.025), ylim=(-1.025, 1.025), xlabel=r"Re $z$", ylabel=r"Im $z$")
        ax.set_xticks([-1, -.5, 0, .5, 1])
        ax.set_yticks([-1, -.5, 0, .5, 1])
        ax.tick_params(length=3, color="#8f9698", labelsize=9)
        for edge in ("top", "right"):
            ax.spines[edge].set_visible(False)
        for edge in ("bottom", "left"):
            ax.spines[edge].set_color("#a7aaa6")
        if i == 0:
            ax.scatter([.5], [0], s=26, facecolors="none", edgecolors="white", linewidths=1.4)
            ax.annotate(r"$F(1/2)=\rho$", xy=(.5, 0), xytext=(.22, .25), color="white",
                        fontsize=10, arrowprops={"arrowstyle": "-", "color": "white", "lw": .8})
        bar_ax = fig.add_axes([left + .014, .115, .35, .018])
        bar = fig.colorbar(im, cax=bar_ax, orientation="horizontal",
                           ticks=[m for m in marks if m <= norm.vmax])
        bar.outline.set_visible(False)
        bar.ax.tick_params(length=2, labelsize=9)
        if i == 0:
            bar.ax.set_xticklabels([f"{m:g}" for m in marks if m <= norm.vmax])
        if i == 1:
            bar.ax.set_xticklabels([r"$-\pi$", r"$-\pi/2$", "0", r"$\pi/2$", r"$\pi$"])
    fig.text(.075, .035, "Open disk  |z| < 1   •   Outermost sampled radius 0.999512   •   "
             "Series-tail bound below 10⁻⁹ at every sampled point", fontsize=10, color="#454b50")
    output.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(output, dpi=180, facecolor=fig.get_facecolor())
    plt.close(fig)
    return n, float(radii[-1]), vmax


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("research/figures/digit-series.png"))
    args = parser.parse_args()
    n, r, peak = render(args.output)
    print(f"{args.output}: {n} odd-prime coefficients, largest sample radius {r}, peak |F| {peak:.6g}")
