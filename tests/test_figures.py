"""Exercise the scientific plot entry points and check the digit and phase convention."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import base64
import cmath
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(importlib.util.find_spec("numpy") and importlib.util.find_spec("matplotlib"),
                     "requires the plotting dependencies NumPy and Matplotlib")
class TestScientificFigures(unittest.TestCase):
    def render(self, script, path, *extra):
        env = {**os.environ, "MPLCONFIGDIR": str(path.parent / "mplcache")}
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / script),
                        "--output", str(path), *extra], check=True, env=env, capture_output=True)

    def test_static_figures(self):
        with tempfile.TemporaryDirectory() as tmp:
            for script in ("plot_digit_series.py", "plot_digit_surface.py"):
                with self.subTest(script=script):
                    output = Path(tmp) / "figure.png"
                    self.render(script, output)
                    data = output.read_bytes()
                    self.assertEqual(data[:8], b"\x89PNG\r\n\x1a\n")
                    width, height = struct.unpack(">II", data[16:24])
                    self.assertGreaterEqual(min(width, height), 1000)

    def test_interactive_values(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "surface.html"
            self.render("interactive_digit_surface.py", path, "--rings", "6", "--angles", "12")
            html = path.read_text()
        mesh = json.loads(re.search(r"const DATA = (.*);", html).group(1))
        count = 6 * 12
        self.assertEqual(mesh["columns"], 12)
        self.assertEqual(len(mesh["radii"]), 6)
        words = struct.unpack(f"<{2 * count}H", base64.b64decode(mesh["data"]))
        # Trial division supplies the coefficients independently of the plotting scripts.
        primes = [p for p in range(3, 1300, 2)
                  if all(p % d for d in range(3, math.isqrt(p) + 1, 2))]
        j, k = 1, 1
        z = mesh["radii"][j] * cmath.exp(2j * math.pi * k / 12)
        value = sum(z ** n for n, p in enumerate(primes, 1) if p % 4 == 3)
        self.assertLess(abs(z) ** (len(primes) + 1) / (1 - abs(z)), 1e-12)
        i = 12 * j + k
        height = mesh["low"] + words[i] * (mesh["high"] - mesh["low"]) / 65534
        phase = words[count + i] * (2 * math.pi / 65536) - math.pi
        self.assertAlmostEqual(height, math.log(abs(value)), delta=0.00011)
        self.assertAlmostEqual(phase, cmath.phase(value), delta=0.00005)
