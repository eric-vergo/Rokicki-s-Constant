# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
"""Compile a combined prime and approximation proof against a prepared Tau Ceti cache, in isolation.

The checked 4.33 inputs are from frenzymath/FormalPantheon (Apache 2.0).
Apply compatibility edits only in the private build and retain the source notices.
"""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".lake/scratch/tau437"
MATH = BASE / "mathlib"
BATT = MATH / ".lake/packages/batteries"
GAPS = ROOT / ".lake/shiu-check/source/src/latest/.lake/packages/BoundedGaps/BoundedGaps"
BIN = Path(os.environ["LEAN_SYSROOT"]) / "bin"
SOURCES = {"BoundedGaps": GAPS, "Mathlib": MATH, "Batteries": BATT,
           "PrimeNumberTheoremAnd": ROOT / "vendor"}
LOCAL = {"RokickiConstant", "RokickiConstantPNT", "research"}
IMPORT = re.compile(r"^(?:(?:public|meta|private|all) )*import (?:all )?([.\w]+)", re.M)
SMOOTH = sys.argv[1:] == ["--smooth"]
END = {
    "--layers": "research.external.MixedLayersNative",
    "--far": "research.external.MixedFarNative",
    "--shared": "research.external.MixedSharedNative",
    "--cluster": "research.external.MixedBoxNative",
    "--shifts": "research.external.ShiftConvergent",
    "--wide": "research.external.WideOrder",
}.get(sys.argv[1] if len(sys.argv) > 1 else "", "research.external.MixedJointNative")
SMOOTH_MODULES = (
    "SmoothPackingTargets", "SmoothBins", "SmoothPacking", "SmoothCount",
    "SmoothModelTargets", "SmoothModel", "SmoothBridgeTargets", "SmoothBridge",
    "SmoothExampleTargets", "SmoothExample",
)
CLUSTER_MODULES = (
    "MixedClusterTargets", "MixedClusterRatio", "MixedClusterDivisor", "MixedPattern",
    "MixedCluster", "MixedAreaTargets", "MixedArea", "MixedBox", "external.MixedCluster",
    "external.MixedBoxNative",
)
SHARED_MODULES = CLUSTER_MODULES + (
    "MixedSharedTargets", "MixedDisplacementTargets", "MixedEdgeRatio", "MixedEdgeSystem",
    "MixedShared", "MixedSharedReturnTargets", "MixedSharedReturn", "external.MixedShared",
    "external.MixedSharedNative",
)
FAR_MODULES = (
    "MixedFarTargets", "MixedFarStripTargets", "MixedFarPeriodTargets",
    "MixedFarRatio", "MixedFar", "MixedFarReturn", "external.MixedFar",
    "external.MixedFarNative",
)
LAYER_MODULES = FAR_MODULES + (
    "MixedLayerTargets", "MixedLayerAxis", "MixedLayers", "MixedLayerSpacing",
    "MixedLayerCountTargets", "MixedLayerCount", "MixedLayerReturn", "external.MixedLayersNative",
)
PATCHES = {
    "GranvilleRamarePrefix": ("| h X ih =>", "| ind X ih =>", 1),
    "SquarefreeReciprocalCoefficient": ("Finset.prod_le_prod ", "Finset.prod_le_prod₀ ", 1),
    "GranvilleRamareLcmMain": ("coprime_div_gcd_of_squarefree heSq hdPos.ne'",
                               "coprime_div_gcd_of_squarefree (n := d) heSq", 2),
}


def proof_edits(name, text):
    """Apply to hash-checked files only. Line numbers refer to the 4.33 manifest."""
    if name in PATCHES:
        old, new, count = PATCHES[name]
        if text.count(old) != count:
            raise ValueError(name)
        return text.replace(old, new)
    lines = text.splitlines(keepends=True)
    if name == "TwoFrequencyPerronKernel":
        lines[74:76] = ["        rw [add_comm, mul_add t beta alpha, mul_sub t beta alpha]\n"]
    if name == "TrigonometricIdentity":
        # Prove the field identity abstractly to avoid unfolding sine in the kernel.
        lines[55:61] = ["""  have h : Real.pi * (x s - x t) =
      Real.pi * (x r - x t) - Real.pi * (x r - x s) := by ring
  exact nativeCsc (Real.cos (Real.pi * (x r - x s))) (Real.cos (Real.pi * (x r - x t)))
    hrs0 hrt0 hst0 ((congrArg Real.sin h).trans (Real.sin_sub _ _))
"""]
        lines[41:41] = ["""private theorem nativeCsc {A B C : ℝ} (D E : ℝ) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (he : C = B * D - E * A) :
    ((A⁻¹ : ℝ) : ℂ) * ((B⁻¹ : ℝ) : ℂ) =
      ((C⁻¹ : ℝ) : ℂ) * (((D * A⁻¹ : ℝ) : ℂ) - ((E * B⁻¹ : ℝ) : ℂ)) := by
  norm_cast
  field_simp
  rw [he]
  ring

"""]
    return "".join(lines)


def order(src):
    """Postorder traversal. Read no Shiu or Erdos project sources."""
    hashes = {} if SMOOTH else dict(reversed(s.split()) for s in
                  (ROOT / "research/primitive-mean-sources.sha256").read_text().splitlines())
    modules = {}
    shutil.copyfile(ROOT / "LICENSE", src / "LICENSE")
    for package, lic in [("BoundedGaps", GAPS.parent / "LICENSE"),
                         ("PrimeNumberTheoremAnd", ROOT / "vendor/LICENSE.PrimeNumberTheoremAnd"),
                         ("Mathlib", MATH / "LICENSE"), ("Batteries", BATT / "LICENSE")]:
        if not SMOOTH or package in {"Mathlib", "Batteries"}:
            shutil.copyfile(lic, src / ("LICENSE." + package))

    def visit(name):
        if name in modules:
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", name):
            raise ValueError(name)
        pkg = name.split(".")[0]
        if SMOOTH and pkg not in LOCAL | {"Mathlib", "Batteries", "Lean"}:
            raise ValueError(f"Unexpected smooth count dependency: {name}")
        if pkg in {"TauCeti", "Lean"}:
            return
        if pkg not in SOURCES and pkg not in LOCAL:
            raise ValueError(name)
        path = Path(name.replace(".", "/") + ".lean")
        root = SOURCES.get(pkg, ROOT)
        if pkg in {"Mathlib", "Batteries"}:
            if (root / ".lake/build/lib/lean" / path.with_suffix(".olean")).is_file():
                return
        data = (root / path).read_bytes()
        text = data.decode()
        if pkg == "BoundedGaps":
            if hashlib.sha256(data).hexdigest() != hashes.pop(str(path)):
                raise ValueError(path)
            text = proof_edits(path.stem, text)
            text = "-- Modified for Lean 4.33 and 4.37 compatibility. Original notices below.\n" + text
        for dep in IMPORT.findall(text):
            visit(dep)
        (src / path).parent.mkdir(exist_ok=True, parents=True)
        (src / path).write_text(text)
        modules[name] = path

    if SMOOTH:
        for name in SMOOTH_MODULES:
            visit("research." + name)
    else:
        visit(END)
    if hashes:
        raise ValueError("Unexpected BoundedGaps closure")
    return modules


def mirror(cache, build, folder, parents):
    """Link existing Mathlib/Batteries siblings only outside writable output paths."""
    (build / folder).mkdir(exist_ok=True)
    for child in (cache / folder).iterdir():
        path = folder / child.name
        if path in parents:
            mirror(cache, build, path, parents)
        else:
            (build / path).symlink_to(child)


def check(work):
    src, build = work / "src", work / "build"
    src.mkdir()
    build.mkdir()
    modules = order(src)
    parents = {p for path in modules.values() for p in path.parents}
    for package in ("Mathlib", "Batteries"):
        if Path(package) in parents:
            mirror(SOURCES[package] / ".lake/build/lib/lean", build, Path(package), parents)
    extra = "" if SMOOTH else f"{BASE}/build:"
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=f"{build}:{extra}" + (BASE / "libpath").read_text().strip())
    for i, (name, path) in enumerate(modules.items(), 1):
        obj = build / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        if any(p.is_symlink() for p in obj.parent.glob(obj.name + "*")):
            raise ValueError(f"Partial cache at {path}")
        options = ["-DmaxHeartbeats=800000"]
        if name.split(".")[0] in LOCAL:
            options.append("-DautoImplicit=false")
        print(f"{i}/{len(modules)} {name}", flush=True)
        subprocess.run([BIN / "lean", *options, "-R", src, "-o", obj, src / path],
                       cwd=src, env=env, check=True)
    if SMOOTH:
        replay = ["research." + m for m in SMOOTH_MODULES]
    elif sys.argv[1:] == ["--layers"]:
        replay = ["research." + m for m in LAYER_MODULES]
    elif sys.argv[1:] == ["--far"]:
        replay = ["research." + m for m in FAR_MODULES]
    elif sys.argv[1:] == ["--shared"]:
        replay = ["research." + m for m in SHARED_MODULES]
    elif sys.argv[1:] == ["--cluster"]:
        replay = ["research." + m for m in CLUSTER_MODULES]
    else:
        replay = [END]
    for name in replay:
        subprocess.run([BIN / "leanchecker", "-v", name], cwd=src, env=env, check=True)


if __name__ == "__main__":
    if Path.cwd() != BASE or Path(os.environ["HOME"]) != BASE / "home":
        raise SystemExit("Run bash research/check-mixed-native.sh --joint, --wide, --shifts, --cluster, --shared, --far, --layers or --smooth")
    if not SMOOTH:
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=GAPS, text=True)
        if rev.strip() != "ffbb65c21afc8a36ace67720f1b0df1c63d26bd1":
            raise ValueError("Unexpected BoundedGaps pin")
    with tempfile.TemporaryDirectory(dir=BASE / "tmp") as temp:
        check(Path(temp))
