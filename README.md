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
`Comparator/RhoIrrational/Solution.lean`. The library states it for its own constant, which is the
same number: `import RokickiConstant` gives

```lean
theorem Real.irrational_rokickiConstant : Irrational Real.rokickiConstant
```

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
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project. If
`Σ_{k<n} χ₄(p_{k+2}) = c·n + O(1)`, summation by parts against the weights `log p` gives `(1 - c)·ϑ(x; 4, 1) - (1 + c)·ϑ(x; 4, 3) = O(log x)` along the primes `x`, where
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
| `RokickiConstant/Irrational.lean` | `Real.irrational_rokickiConstant`, and the reduction of irrationality to the linear case of the character sums, which both proofs use |
| `RokickiConstantPNT/CharacterSums.lean` | second proof that the partial sums of `χ₄` over the odd primes are not linear, by the prime number theorem in arithmetic progressions |
| `RokickiConstantPNT/Irrational.lean` | the irrationality of `Real.rokickiConstant` from the reduction and the progression argument |
| `RokickiConstantPNT/MainTheorem.lean` | `RokickiConstant.PNT.rho_irrational`, the second proof of the main theorem |
| `vendor/PrimeNumberTheoremAnd/` | vendored part of PrimeNumberTheoremAnd proving `WeakPNT_AP`; generated, do not edit |
| `scripts/vendor-pnt.py` | regenerates `vendor/PrimeNumberTheoremAnd/` from the pinned upstream commit |
| `Comparator/RhoIrrational/Challenge.lean` | the comparator as a challenge: `rho` defined directly from the specification and `theorem rho_irrational : Irrational rho := by sorry` |
| `Comparator/RhoIrrational/Solution.lean` | identifies `rho` with `Real.rokickiConstant` and cites the library theorem |
| `Comparator/PrimeSeries/` | the direct series challenge and its solution via the prime number theorem in arithmetic progressions |
| `blueprint/` | the Verso blueprint: introduction, chapters, dependency graph |
| `scripts/ci-pages.sh` | builds the libraries and the site and checks them before publication |
| `scripts/test-ci-pages.sh` | tests `scripts/ci-pages.sh` with synthetic inputs and a stand-in for Lake |
| `scripts/rho.py` | numerical enclosure of `ρ` with exact rational arithmetic, independent of the Lean development |
| `scripts/site_fixture.py` | stands in for Lake in `scripts/test-ci-pages.sh` |
| `scripts/check-sources.lean` | checks that every Lean signature shows all its hypotheses, that the libraries keep to their namespaces, and that the headers and these tables are complete |
| `scripts/check-site.py` | checks on the built site the displayed hypotheses, the edges at the digits and at `ρ`, the figure page's commands and the third-party notices |
| `scripts/check-search.py` | checks in Chromium and WebKit that the built site's search finds a page and opens it |
| `scripts/check-figure-table.lean` | checks that the generator finds the data of the site's diagram |
| `scripts/test-illustrations.js` | checks the layout of the illustrations, run in the browser console on a chapter page |
| `scripts/test_rho.py` | checks printed prime indices and values, binary digits, terms, partial sums, bounds and the quoted prefixes listed below |
| `scripts/rho_text.py` | reads the output of `scripts/rho.py` and the prefixes of `ρ` quoted in the files, for `scripts/test_rho.py` |
| `scripts/test_rho_text.py` | tests `scripts/rho_text.py` on synthetic text, without SymPy |

The files of `RokickiConstant/` and `Comparator/RhoIrrational/` are Lean
[modules](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#module-scopes), as
in Mathlib: `module`, `public import` for what the statements need (`import` for what only the
proofs need), and `@[expose] public section` in the files with definitions, so that their bodies
unfold in downstream proofs. The blueprint chapters are not modules; see `blueprint/README.md`.

## Comparator

`Comparator/RhoIrrational/Challenge.lean` states the problem in the most direct terms, with no
reference to the development: `rho` as the specified series over `Nat.nth Nat.Prime`, and
`Irrational rho` left as `sorry`. `Comparator/RhoIrrational/Solution.lean` proves this statement:
the equality `rho_eq_rokickiConstant` identifies the two definitions, and the rest is the library
theorem `Real.irrational_rokickiConstant`.

The second challenge, `Comparator/PrimeSeries/Challenge.lean`, writes the series directly
in the statement of `RokickiConstant.PNT.irrational_prime_series`. Its solution uses
`Real.primeSeries_eq_rokickiConstant` and `RokickiConstant.PNT.irrational_rokickiConstant`.
This argument shares the reduction
`RokickiConstant.irrational_rokickiConstant_of_not_linear` with the first proof, and with it the
bounded-sums contradiction. It imports
neither the first solution nor the wrapper `RokickiConstant.PNT.rho_irrational`, which
uses the first solution's definition of `rho`.

On Linux with the sandbox available, check each challenge with the same permitted axioms
(`propext`, `Quot.sound` and `Classical.choice`).

```sh
lake comparator --config Comparator/RhoIrrational/comparator.json
lake comparator --config Comparator/PrimeSeries/comparator.json
```

The sandbox is [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`). It must be
installed, and it needs either unprivileged user namespaces or to be installed setuid root. Ubuntu
24.04 restricts such namespaces by default (`kernel.apparmor_restrict_unprivileged_userns = 1`),
and both commands then stop with

```text
bwrap: setting up uid map: Permission denied
error: Child exited with 1
```

This message is about the system, not about the proofs: nothing has been compared yet.
`bwrap --ro-bind / / --unshare-all true` tries bubblewrap alone, with separate namespaces as Lake
uses them. Where they are refused it stops with an error, on Ubuntu 24.04
`bwrap: loopback: Failed RTM_NEWADDR: Operation not permitted`.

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

The numerical scripts need Python 3 and [SymPy](https://www.sympy.org/) (for the primes), which installs
[mpmath](https://mpmath.org/). They were tested with Python 3.12.0, SymPy 1.14.0 and mpmath 1.3.0.
Without SymPy they stop with `ModuleNotFoundError: No module named 'sympy'`; only
`scripts/test_rho_text.py` runs without it. To install SymPy in a virtual environment in the
repository (ignored by git):

```bash
python3 -m venv .venv
.venv/bin/pip install sympy==1.14.0
```

Then:

```bash
.venv/bin/python scripts/rho.py       # p_2..p_400, 60 decimal places
.venv/bin/python scripts/rho.py 70 5  # p_2..p_70, 5 decimal places
.venv/bin/python scripts/test_rho.py  # the numerical checks
python3 scripts/test_rho_text.py      # synthetic text tests only
```

`scripts/test_rho.py` encloses `ρ` again with the primes up to `p_3000`, found by its own sieve,
and checks with exact fractions that every bound the script prints for a range of arguments holds,
and that the values `0.70040013796579773…` (this README, `RokickiConstant/Defs.lean`, the
blueprint) and `0.700400137965…` (the RhoIrrational files) are truncations of `ρ`.
Each quoted prefix has a required context and length. The sieve also supplies the expected
prime, the binary line and the binary prefix in `RokickiConstant/Defs.lean`.
The synthetic tests check the output format and rejection of malformed text without SymPy.

## Blueprint

The blueprint is published at **<https://eric-vergo.github.io/Rokicki-s-Constant/>**.

It is a [Verso blueprint](blueprint/README.md): an introduction, chapters that follow the files of
the development, a chapter for the second proof, a dependency graph covering both proofs whose nodes
are linked to the Lean declarations and coloured by the status of their Lean code, and a Project
Stats page. Each statement is shown beside the Lean source of its declarations, and figures and
equations stand above the text that explains them. The generator is the fork
[eric-vergo/verso-blueprint](https://github.com/eric-vergo/verso-blueprint). See the
`VersoBlueprint` entry in `lakefile.toml` for the exact revision.

### What the kernel replay covers

The generator selects the Lean declarations linked by blueprint nodes and their Lean code
blocks, and the theorems judged in the Comparator headlines. It exports eligible declarations
and their dependencies, including those from other packages and Lean itself. Both kernel
checkers, `con-leche` and `con-ron`, must accept the export. A declaration that is unsafe, is
in the wrong module, or depends on an axiom outside `propext`, `Classical.choice` and
`Quot.sound` (including `sorryAx`) is ineligible. Replay makes no claim about unrelated
declarations. Local previews can reuse an earlier acceptance of the same export.

### Checking a publication

Run `./scripts/ci-pages.sh` from a clean checkout with the project's Lean toolchain installed
by elan and no existing `_out/site/html-multi`. Publication requires a generator revision with
`scripts/check_replay_evidence.py`, `scripts/promote_site.py` and evidence for the Comparator
index. The script fails if the pinned package lacks this support.

The script disables acceptance record reuse, sets a fresh build identifier and requires
exactly one SHA-256 digest from the successful generator process. Generation uses a fresh
directory outside the checkout under `TMPDIR` (default `/tmp`). The script transfers the
result to private staging under `_out/site`. Neither `_out` nor `_out/site` may be a symbolic
link. Keep those directories stable during publication. The script runs `vbp check` on
the staged site and requires a successful exit and a single JSON report with top-level
`"ok": true` and an empty `errors` array. It checks the receipt against that digest, the
build identifier and the two checker programs in the installed Lean toolchain. Only after
all checks pass does it confirm that the staging and output directories retain their
identities and rename the site to `_out/site/html-multi`. This requires exclusive rename
support on macOS or Linux. Even an empty preview created during verification prevents
promotion. These checks rely on the trusted build process, toolchain and dependencies.
A copy of the receipt alone cannot establish those facts.

The verifier requires both `RhoIrrational` (`rho_irrational`) and `PrimeSeries`
(`RokickiConstant.PNT.irrational_prime_series`) to have matching statements, the three
permitted axioms, proved verdicts and coverage by the same freshly accepted export. It checks
the challenge, solution and configuration files and the bytes of Project Stats, the Comparator
index and both challenge pages. Run `bash scripts/test-ci-pages.sh` to exercise the verifier
and publication script with synthetic inputs and a stand-in for Lake; it needs the packages that
`lake exe cache get` fetches.

The site compares both solutions with their challenges in the compiled environment.
The publication script does not run `lake comparator`, which rebuilds
each challenge and its solution in a sandbox. Run each comparison separately with the commands
in the [Comparator section](#comparator).

### What the marks say

The status marks and counts on the site are about the Lean code only: they say whether the linked
Lean declarations, and what they use, are free of `sorry`, as read from the build the site was
generated from. No tool checks that an informal statement says the same as its Lean statement.

The site shows a declaration by its source text, in which the hypotheses of a `variable` command
would be missing. The libraries therefore write every hypothesis in the signature, which
`scripts/check-sources.lean` checks against the compiled declarations.

To build and serve it locally, from the repository root:

```bash
lake exe cache get            # Mathlib's prebuilt files
lake build                    # the development and the RhoIrrational solution
lake exe vbp build --serve    # the site, served at http://localhost:8000
```

The first site build takes much longer than `lake build`: Mathlib's prebuilt files do not cover the
site's generator, so it also compiles Verso, Verso Blueprint, SubVerso, LeAnTeX, PILean, Illuminate
and VersoSlides. Lake shows its progress in a terminal, for example
`[2079/2687] Running PILean.Video.H264.Read (+ 3 more)`. Later builds reuse the compiled files. The
site is written to `_out/site/html-multi/`. GitHub Actions (`.github/workflows/blueprint.yml`)
rebuilds and publishes it on every push to `main`.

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
lake env lean --run scripts/check-sources.lean  # after these builds: signatures, names, headers
```

## Authors

Eric Vergo, GPT-6.3 Astra (OpenAI) and Claude (Anthropic). The header of each file names its authors.

## Licence

The project is released under the [Apache License 2.0](LICENSE). The vendored files in
`vendor/PrimeNumberTheoremAnd/` come from
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), also under the
Apache License 2.0; their licence is in
[`vendor/LICENSE.PrimeNumberTheoremAnd`](vendor/LICENSE.PrimeNumberTheoremAnd). The site lists the
licences of the scripts and fonts that it ships on its page "Third-party notices".
