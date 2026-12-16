# Rokicki's constant

A Lean 4 / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of
**Rokicki's constant**

    ρ = Σ_{k ≥ 2} [p_k ≡ 3 (mod 4)] / 2^(k-1) = 0.70040013796579773…

where `3 = p_2 < p_3 < …` are the odd primes, and of the theorem that `ρ` is irrational.
The Lean development proves irrationality only; the decimal digits above come from a numerical
computation outside it (see [Numerical value](#numerical-value)).

`ρ` is the limit of `A362583(n) / 2^(n-1)`, where [OEIS A362583](https://oeis.org/A362583) is the
integer whose binary digits record, prime by prime, whether `p_k ≡ 3 (mod 4)`. Tom Rokicki
observed that this normalized sequence converges. The OEIS index starts at `n = 2`.
Lean counts digits instead. For a prefix of length `m ≥ 1` the index is `n = m + 1`,
so `Real.oeisA362583 m / 2^m` represents the same fraction. The empty prefix has value zero.

```text
prime          p₂      p₃    …   pₘ₊₁
odd prime      q₀      q₁    …   qₘ₋₁
binary digit   d₀      d₁    …   dₘ₋₁
weight         2⁻¹     2⁻²   …   2⁻ᵐ
```

Dividing the prefix by `2^m` changes each place value `2^(m-1-k)` into `1/2^(k+1)`.
Thus the normalized prefixes are exactly the partial sums of the defining series.

The blueprint, with the statements beside their Lean code and a dependency graph, is at
<https://eric-vergo.github.io/Rokicki-s-Constant/>.

## Main result

```lean
noncomputable def rho : ℝ :=
  ∑' k : ℕ, (if Nat.nth Nat.Prime (k + 1) % 4 = 3 then (1 : ℝ) else 0) / 2 ^ (k + 1)

theorem rho_irrational : Irrational rho
```

stated in `Comparator/RhoIrrational/Challenge.lean` and proved in
`Comparator/RhoIrrational/Solution.lean`.

The proof does not use the prime number theorem. If `ρ` were rational its binary digits would be
eventually periodic, so the partial sums `Σ_{k<n} χ₄(p_{k+2})` of the nontrivial Dirichlet
character modulo `4` over the odd primes would be `c·n + O(1)`. Both `c ≠ 0` and `c = 0` are
ruled out by the Euler product `L(s, χ₄) = exp(Σ_p χ₄(p) p^{-s} + Σ_p Σ_{m≥2} χ₄(p)^m p^{-ms}/m)`:
the first by letting `s → 1⁺` (where `L(1, χ₄) ≠ 0`), the second by continuing the identity to
`re s > 1/2` and letting `s → 1/2⁺`, where the prime-power part blows up while the entire
function `L(·, χ₄)` stays bounded.

### A second proof, by the prime number theorem

```lean
theorem RokickiConstant.PNT.rho_irrational : Irrational rho
```

in `RokickiConstantPNT/MainTheorem.lean` proves the same statement with the case `c ≠ 0` handled
by the prime number theorem in arithmetic progressions, `WeakPNT_AP` of the
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project. If `Σ_{k<n} χ₄(p_{k+2}) = c·n + O(1)`, summation by parts against the weights
`log p` gives `(1 - c)·ϑ(x; 4, 1) - (1 + c)·ϑ(x; 4, 3) = O(log x)` along the primes `x`, where
`ϑ(x; 4, a) = Σ_{p < x, p ≡ a (mod 4)} log p`. The prime number theorem gives
`ϑ(x; 4, a) = x/2 + o(x)` for `a = 1, 3`, so the left side is `-c·x + o(x)` and `c = 0`.

The case `c = 0` is the same in both proofs. The prime number theorem does not decide it: it
gives `π(x; 4, 1) - π(x; 4, 3) = o(π(x))`, which is what bounded partial sums predict.

## Layout

| File | Contents |
|---|---|
| `RokickiConstant/Defs.lean` | `Real.rokickiDigit`, `Real.rokickiConstant`, the odd primes, link to `ZMod.χ₄` |
| `RokickiConstant/BinaryExpansion.lean` | rationals have eventually periodic binary expansions |
| `RokickiConstant/PartialSums.lean` | partial sums of eventually periodic sequences; summation by parts; Abel series |
| `RokickiConstant/Chi4.lean` | the character `chi4` at the odd primes; sums over the primes; divergence of `Σ_p p^(-σ)` as `σ → 1⁺` |
| `RokickiConstant/EulerProduct.lean` | Euler product of `L(s, χ₄)` as `exp (primePart + primePowerPart)`; analytic properties of the prime-power part |
| `RokickiConstant/CharacterSums.lean` | the partial sums of `χ₄` over the odd primes are neither bounded nor linear |
| `RokickiConstantPNT/CharacterSums.lean` | second proof that the partial sums of `χ₄` over the odd primes are not linear, by the prime number theorem in arithmetic progressions |
| `RokickiConstantPNT/Irrational.lean` | the progression argument for `Real.rokickiConstant`, sharing the Euler product proof for bounded sums |
| `RokickiConstantPNT/MainTheorem.lean` | `RokickiConstant.PNT.rho_irrational`, the second proof of the main theorem |
| `vendor/PrimeNumberTheoremAnd/` | vendored part of PrimeNumberTheoremAnd proving `WeakPNT_AP`; generated, do not edit |
| `scripts/vendor-pnt.py` | regenerates `vendor/PrimeNumberTheoremAnd/` from the pinned upstream commit |
| `Comparator/RhoIrrational/Challenge.lean` | the comparator as a challenge: `rho` defined directly from the specification and `theorem rho_irrational : Irrational rho := by sorry` |
| `Comparator/RhoIrrational/Solution.lean` | the Euler product proof, identifying `rho` with `Real.rokickiConstant` |
| `Comparator/PrimeSeries/` | the direct series challenge and its solution via the prime number theorem in arithmetic progressions |
| `blueprint/` | the Verso blueprint: introduction, chapters, dependency graph |
| `scripts/rho.py` | numerical enclosure of `ρ` with exact rational arithmetic, independent of the Lean development |
| `scripts/test_rho.py` | checks printed prime indices and values, binary digits, terms, partial sums, bounds and the quoted prefixes listed below |

The files of `RokickiConstant/` and `Comparator/RhoIrrational/` are Lean
[modules](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#module-scopes), as
in Mathlib: `module`, `public import` for what the statements need (`import` for what only the
proofs need), and `@[expose] public section` in the files with definitions, so that their bodies
unfold in downstream proofs. The blueprint chapters are not modules; see `blueprint/README.md`.

## Comparator

`Comparator/RhoIrrational/Challenge.lean` states the problem in the most direct terms, with no
reference to the development: `rho` as the specified series over `Nat.nth Nat.Prime`, and
`Irrational rho` left as `sorry`. `Comparator/RhoIrrational/Solution.lean` proves this statement.
The equality `rho_eq_rokickiConstant` identifies the two definitions, so the result also
gives `Real.irrational_rokickiConstant`.

The second challenge, `Comparator/PrimeSeries/Challenge.lean`, writes the series directly
in the statement of `RokickiConstant.PNT.irrational_prime_series`. Its solution uses
`Real.primeSeries_eq_rokickiConstant` and `RokickiConstant.PNT.irrational_rokickiConstant`.
This argument shares the bounded-sums contradiction with the first proof. It imports
neither the first solution nor the wrapper `RokickiConstant.PNT.rho_irrational`, which
uses the first solution's definition of `rho`.

On Linux with the sandbox available, check each challenge with the same permitted axioms
(`propext`, `Quot.sound` and `Classical.choice`).

```sh
lake comparator --config Comparator/RhoIrrational/comparator.json
lake comparator --config Comparator/PrimeSeries/comparator.json
```

## Status

Complete: `lake build` (the development and the RhoIrrational solution) succeeds with no `sorry` and
no warnings, and `#print axioms rho_irrational` reports only `propext`, `Classical.choice` and `Quot.sound`.
`lake build ComparatorChallenge PrimeSeriesChallenge` elaborates both challenges and reports one
intentional `sorry` in each. `lake build PrimeSeriesSolution` checks the second solution.

The second proof is the library `RokickiConstantPNT`, which is not a default target:
`lake build RokickiConstantPNT` builds it, together with the vendored part of
PrimeNumberTheoremAnd it imports. The build has no `sorry`, its only warnings are
Lake's notes that the vendored files are not written for the module system, and
`#print axioms RokickiConstant.PNT.rho_irrational` reports only `propext`, `Classical.choice` and
`Quot.sound`.

### Vendored PrimeNumberTheoremAnd

`vendor/PrimeNumberTheoremAnd/` holds the six files of PrimeNumberTheoremAnd (tag `v4.34.0`) that
`WeakPNT_AP` needs. They are generated by `scripts/vendor-pnt.py`, which removes that project's
LeanArchitect annotations (its `blueprint` attribute clashes with Verso Blueprint's), cuts
`Wiener.lean` after `WeakPNT_AP`, drops three unused lemmas that rest on `sorry`, and replaces 16
proof steps that no longer elaborate on Mathlib `v4.36.0` (renamed lemmas, and tactic steps that
run out of heartbeats or meet a changed normal form). No statement is modified, and every other
proof that is kept is the upstream proof. See [`vendor/README.md`](vendor/README.md).

## Numerical value

`scripts/rho.py` is an independent numerical check, not part of the proof: no theorem of the Lean
development is about a decimal digit of `ρ` (the value appears there in docstrings only). It sums
the series over the primes `p_2, …, p_N` exactly, as a fraction `r`, so that `r ≤ ρ < r + 2^-(N-1)`
(the omitted digits are not all `1`), and prints these two endpoints rounded outward to the
requested number of decimal places: the lower one down, the upper one up. Each printed bound is
compared with the exact endpoint before it is printed. The line `rho = …` is the lower bound cut
off after as many places as the two bounds determine (all of them when the upper bound exceeds the
lower by one unit in the last place), which is the decimal expansion of `ρ` cut off after its last
digit; it is left out when the bounds determine no decimal place.

```bash
python3 scripts/rho.py            # p_2..p_400, 60 decimal places
python3 scripts/rho.py 70 5       # p_2..p_70, 5 decimal places
python3 scripts/test_rho.py       # the numerical checks
python3 scripts/test_rho_text.py  # synthetic text tests only
```

`scripts/test_rho.py` encloses `ρ` again with the primes up to `p_3000`, found by its own sieve,
and checks with exact fractions that every bound the script prints for a range of arguments holds,
and that the values `0.70040013796579773…` (this README, `RokickiConstant/Defs.lean`, the
blueprint) and `0.700400137965…` (the RhoIrrational files) are truncations of `ρ`.
Each quoted prefix has a required context and length. The sieve also supplies the expected
prime, the binary line and the binary prefix in `RokickiConstant/Defs.lean`.
The synthetic tests check the output format and rejection of malformed text without SymPy.

The numerical scripts need Python 3 and [SymPy](https://www.sympy.org/) (for the primes), which installs
[mpmath](https://mpmath.org/). They were tested with Python 3.12.0, SymPy 1.14.0 and mpmath 1.3.0.
To install them in a virtual environment in the repository (ignored by git):

```bash
python3 -m venv .venv
.venv/bin/pip install sympy==1.14.0
.venv/bin/python scripts/rho.py
.venv/bin/python scripts/test_rho.py
```

## Blueprint

The blueprint is published at **<https://eric-vergo.github.io/Rokicki-s-Constant/>**.

It is a [Verso blueprint](blueprint/README.md): an introduction, one chapter per file of the
development, a chapter for the second proof, a dependency graph covering both proofs whose nodes
are linked to the Lean declarations and coloured by the status of their Lean code, and a Project
Stats page. Each statement is shown beside the Lean source of its declarations. The site is built
with the fork [eric-vergo/verso-blueprint](https://github.com/eric-vergo/verso-blueprint) at commit
`cc82fb88974659b6890997a1975d21f7cd4d280c` (pinned in `lakefile.toml`).

### What the kernel replay covers

While the site is built, Verso Blueprint runs a kernel replay, and the headlines and the green marks
and counts appear only where it accepted; the Project Stats page reports it. The fork's README at
commit `9d8708dc` of its `v4.36.0` branch
([README](https://github.com/eric-vergo/verso-blueprint/blob/9d8708dc7222002d79b6d6e8db881a7e95518bec/README.md))
states what the replay covers:

> When a site is generated, the kernel replay checks each Lean declaration that a node of the site
> refers to (the declarations it links to and those of its Lean code blocks) and each theorem that
> a Comparator headline judges, together with every constant it depends on, in the project, in its
> dependencies and in Lean's own library. The two kernel checkers that ship with the Lean toolchain
> (Lean 4.35 and later), `con-leche` and `con-ron`, each check the whole export of these
> declarations, and the replay accepts only when both accept. A declaration that rests on an axiom
> outside Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`; `sorryAx` among
> them), that is unsafe, or that is not in the module where the site places it, is not checked, and
> its node is not shown as proved. Constants that none of these declarations depends on are not
> checked, and the project is not rebuilt from its sources in a sandbox.

The commit this repository pins, `cc82fb88`, is older. It replays the same declarations, with the
same two checkers and the same exclusions; the later commits change it in other respects, among them
the record of earlier acceptances. At `cc82fb88`, an export both checkers accepted is recorded
outside the project (in the user's cache directory, or in the file that
`VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD` names; empty for no record) under the SHA-256 of the export
and its count of declarations and, for each checker, its name, the SHA-256 of its program file and
its Lean version. A later build with the same key reuses that acceptance without running the
checkers, and its Project Stats page says that an identical export was accepted in an earlier run.
Among their changes, the later commits refuse to reuse or record an acceptance when a checker's
program file cannot be read, compute the export's key again from the file the checkers read, give
each checker a read-only copy of the export, and hash the checker programs again after they ran;
`cc82fb88` does not do these. For the publication build, `scripts/ci-pages.sh` sets
`VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD` to the empty string. This disables reading and writing
the acceptance record for that command. Local previews keep the generator's default behavior
unless you set the variable yourself.
The details are in the fork's manual at the pinned commit
([Kernel replay](https://github.com/eric-vergo/verso-blueprint/blob/cc82fb88974659b6890997a1975d21f7cd4d280c/doc/MANUAL.md#kernel-replay)).

The site compares both solutions with their challenges in the environment of the compiled
modules that the replay loads. The publication script checks that the Project Stats page
contains at least one proved verdict and an accepted replay badge. These checks cannot show
that both named theorems received proved verdicts or that both checkers ran for a particular
published site. Run `bash scripts/test-ci-pages.sh` to test the record setting with a stand-in
for Lake.

The publication script does not run `lake comparator`, which rebuilds
each challenge and its solution in a sandbox. Run each comparison separately with the commands
in the [Comparator section](#comparator).

### What the marks say

The status marks and counts on the site are about the Lean code only: they say whether the linked
Lean declarations, and what they use, are free of `sorry`, as read from the build the site was
generated from. No tool checks that an informal statement says the same as its Lean statement.

To build and serve it locally, from the repository root:

```bash
lake exe cache get            # Mathlib's prebuilt files
lake build                    # the development and the RhoIrrational solution
lake exe vbp build --serve    # the site, served at http://localhost:8000
```

The first site build also compiles Verso and Verso Blueprint. The site is
written to `_out/site/html-multi/`. GitHub Actions (`.github/workflows/blueprint.yml`) rebuilds and
publishes it on every push to `main`.

## Building

The project uses Lean `v4.36.0` (see `lean-toolchain`) and Mathlib `v4.36.0`. The development and
both proofs need only Mathlib, plus the vendored part of PrimeNumberTheoremAnd for the second
proof. The blueprint site also uses these dependencies, pinned to commits in `lakefile.toml`:

- [eric-vergo/verso-blueprint](https://github.com/eric-vergo/verso-blueprint), a fork of Verso
  Blueprint, with the matching forks of [Verso](https://github.com/eric-vergo/verso) and
  [SubVerso](https://github.com/eric-vergo/subverso);
- [LeAnTeX](https://github.com/eric-vergo/LeAnTeX) and [PILean](https://github.com/eric-vergo/PILean),
  which Verso Blueprint requires for typesetting and figures (pinned in `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get              # Mathlib's prebuilt files
lake build                      # the development and the RhoIrrational solution
lake build RokickiConstantPNT   # the second proof, with the vendored PrimeNumberTheoremAnd files
lake build ComparatorChallenge PrimeSeriesChallenge  # one intentional `sorry` per challenge
lake build PrimeSeriesSolution  # the direct series statement via the second proof
```

## Licence

The project is released under the [Apache License 2.0](LICENSE). The vendored files in
`vendor/PrimeNumberTheoremAnd/` come from
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), also under the
Apache License 2.0; their licence is in
[`vendor/LICENSE.PrimeNumberTheoremAnd`](vendor/LICENSE.PrimeNumberTheoremAnd).
