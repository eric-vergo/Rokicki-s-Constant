# Independent check of the research artifacts

Authors: Eric Vergo, Claude Sonnet 5.5 (Anthropic), OpenAI Codex (integration checks)

The checker did not write any of the checked modules. It reviewed the working tree of
`research/general-character` (Lean and Mathlib `v4.36.0`), including uncommitted and untracked
files. It ran every command below itself and recorded its results here. It used no git,
made no downloads and changed no settings. The external checkers ran only on sources that were
already cached. The cited papers were not reread, except where noted for BFT.

## Verdict

All theorem statements and axiom checks below passed.

## Commands run

| Check | Result |
|---|---|
| `lake build` (default targets `RokickiConstant`, `Comparator`, `RokickiConstantPNT`) | `Build completed successfully (18332 jobs)`. The root `RokickiConstant.lean` imports all 31 modules in `General/`, including `MahlerTest` and `ResidueRuns`. `RokickiConstantPNT` (root `Errors`, which imports `DigitDensity` and `CharacterSums`) is a default target. Warnings: Mathlib's "consider adding `module`" notes, and the header linter on the 8 files without a copyright line (see I2). |
| `lake env lean RokickiConstant/General/MahlerTest.lean` | Exit 0 with no messages. The build only replayed this module, so this step re-checks it from source. |
| `lake env lean research/independent-check.lean` | Exit 0. All hand checks pass. All 36 `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`. |
| `lake env lean research/AuditExtensions.lean` | Exit 0. 46 declarations, all with the three standard axioms. The `#audit_research` command fails on any other axiom. |
| `lake env lean research/AuditInherited.lean` | Exit 0. 13 declarations, all with the three standard axioms. |
| `bash research/external/check-shiu.sh` (Lean 4.33) | `OK: 9 axiom reports, all [propext, Classical.choice, Quot.sound]`. My first run overlapped with an edit to the adapter and the script and printed a truncated log. A rerun on the stable files passed. |
| `python3 -B research/external/check-szego.py` (Lean 4.36) | The source digests match. `hasNaturalBoundary_digitSeries_rule30` depends on `[propext, Classical.choice, Quot.sound]`. |
| `python3 -B -m unittest discover -s tests` | 22 tests, OK. |

## Statements read against the source

Each item below was read in full, hypotheses and conclusion. The output of `#check` confirms how
the PNT and weighted-residue statements elaborate.

- **PNT.** `PNT.tendsto_classCount_mul_log_div` assumes `1 ≤ q`, `a.Coprime q` and `a < q`, and
  concludes `π(n; q, a) · log n / n → 1/φ(q)`. The digit mean tends to `1/2`.
- **Rate.** Unconditionally: the mean of `Eₙ` tends to `1/2`, `(ρ − A_N/2ᴺ)^(1/N) → 1/2`, and
  `logb 2 (ρ − A_N/2ᴺ) / N → −1`.
- **Dyadic.** For every `ε > 0`, eventually, for **every** integer `a`, `(1/2)^((1+ε)N) < |ρ − a/2ᴺ|`.
- **ℚ-weights.** The case `q = 4` is unconditional: the constant is rational iff `w 1 = w 3`, for
  any `b ≥ 2`. The general criterion, the full set of linear relations
  (`∑ᵤ xᵤ = 1/(b−1)` and its multiples) and the linear independence of `1, xᵤ (u ≠ u₀)` take
  `ShiuHypothesis q` as a hypothesis in 4.36.
- **Quartic.** The order and normalization of `quarticChar` are unconditional. The linear
  independence of `1, Re Z, Im Z` takes `ShiuHypothesis 5`.
- **Normality.** Three properties are equivalent: uniform distribution of `binaryTail rokickiDigit`,
  `ρ.IsNormal 2`, and `ConsecutivePrimesEquidistributed 4`. All three remain open.
- **Natural boundary.** Unconditional in the core: there is no continuation at `1`, and no
  `P = Q·F` on the disk with complex polynomials `P, Q` and `Q ≠ 0`. The full circle is proved
  with `SzegoStatement` as a hypothesis, which `research/external/Szego.lean` discharges.
- **Mahler, degree ≤ 8.** `digitSeries_mahler_eq_zero`: over any field of characteristic 0, if
  `A·F + B·F(z²) = C` with `deg A, deg B, deg C ≤ 8`, then `A = B = C = 0`.
  - The prime table is certified by `decide +kernel`, and an integer left inverse of the
    `18 × 18` matrix (rows `z⁹`…`z²⁶`) is checked in the kernel.
  - I rederived the 27-term digit prefix by hand from the primes up to 103, and it matches.
  - The result excludes only this bounded family of equations. It says nothing about higher
    degrees.
- **The two external proof adapters.** All rerun here:
  - `research/external/Shiu.lean` (Lean 4.33). It uses `MaynardBFT.consecutive_primes` unchanged
    to discharge `ShiuHypothesis q` for every `q > 0`. That gives, unconditionally: the general
    ℚ-weight criterion, the linear relations and independence, the character-encoding criterion,
    quartic independence, and `liminf Eₙ = 0`, `limsup Eₙ = 1`.
  - `research/external/Szego.lean` (Lean 4.36). It proves the natural boundary on the whole
    circle.
- **BFT scope.**
  - The `#check` that `check-shiu.sh` prints matches `BoundedSpanPrimeRuns` symbol for symbol:
    `m > 0`, `C > 0`, `q > 0`, span `≤ q * C`.
  - The docstring and row 3.3′ of `verified-program.md` correctly give the paper's scope:
    Corollary 3 assumes `m ≥ 2` and `q ≥ 3`, with span `≤ q·C_m`.
  - The Lean form covers more cases, but they follow from the paper. For `m = 1` the span is 0.
    For `q = 1, 2`, use `q = 4` and replace `C` by `4C`.
- **Hand checks in `independent-check.lean`.**
  - `ShiuHypothesis 1` holds and `¬ ShiuHypothesis 0`, so the hypothesis is neither vacuous nor
    trivially true.
  - The primes 7, 11 witness `q = 4`, `a = 3`, `L = 2`.
  - `oeisA362583 3 = 5` and `⌊8ρ⌋₊ = 5`.
  - `HasAnalyticContinuationAt` holds for some function at `−1`, so `HasNaturalBoundary` is not
    trivially true.

## Figures

- **`digit-series.png` (2D) and `digit-series-surface.png` (3D)**, inspected as displayed and
  against `scripts/plot_digit_series.py` and `scripts/plot_digit_surface.py`.
  - `sample_ring` computes `Σ dₙ rⁿ e^{+2πinj/K}`, the correct sign. `dₙ` starts at the prime 3,
    and the tail stays below the stated tolerance.
  - The coefficients are real, so the samples are conjugate-symmetric by construction.
  - In both figures, `F(z) ≈ z` near 0 gives white (phase 0) on the positive real axis, warm
    colours for `Im z > 0` and cool colours for `Im z < 0`. The orientation is consistent.
- **3D surface.**
  - The height is `np.log`, the natural log, labelled `ln|F(z)|`.
  - The smallest radius is 0.0025, so `r = 0` is missing. The caption says so, and the bottom of
    the height axis (≈ −6 ≈ ln 0.0025) agrees.
  - The top of the height axis (≈ 7) agrees with `F(0.9995) ≈ 0.5/(1−r) ≈ 10³`.
  - The phase legend uses the same `twilight_shifted` colours and `Normalize(−π, π)` as the 2D
    plot. Faces are coloured by the average of unit phasors, so no seam appears at ±π.
- **Not done.** The permission settings blocked my own Python numerical scripts and the
  regeneration of the figures from their entry points. The checks above therefore come from
  reading the code and the images. They are not an independent recomputation.

## Integration checks by the project owner

The index records which results the external Lean 4.33 and 4.36 adapters close, their source revisions, and the scope of the degree-eight functional-equation theorem. The commands in `RESEARCH.md` reproduce the local verification. Mathlib's header linter emits warnings for files that carry only the project's licence and author lines.

The full CLI and figure suite passes 46 tests with `ROKICKI_SLOW_TESTS=1`. It regenerates both PNGs and the interactive HTML through their public entry points. The HTML test independently recomputes a nonreal sample from primes found by trial division. An offline headless Chromium session rendered the complete 230400-triangle mesh with no WebGL error and exercised rotation, zoom, resetting the view and toggling shading. The reported height and phase use the same natural logarithm and cyclic color scale as the static figure.

## Complexity and continued fractions

The integrated Lean 4.36 build checks thirteen original declarations and 110 research declarations. The Lean 4.33 block-complexity adapter checks the two-step growth bound, the linear lower bound, and the limit of p(L) − 2L against the prime-run proof. The moved definitions of the prime blocks and their cardinality are unchanged. The finite-field theorem, its underlying finite-state obstruction and the upstream Christol theorem also passed a kernel replay of each module against its imports.

The independent continued-fraction checker uses a segmented prime sieve and tests containment in a rational continued-fraction cylinder. The producer instead uses a full sieve and Euclidean division at both endpoints of the open enclosure. At 400000 bits the two methods agree on all 116441 certified quotients. A separate 30-bit command-line test checks the inferred separation bound against every denominator in its test interval using trial-division prime digits and exact integer arithmetic. [Checker](check-cf.py) · [Commands and bounds](error-and-character-experiments.md#certified-approximations)

For the 26-bit continued-fraction bound, trial division of successive odd integers gives
the prefix 10110011010011010110110001. Independently of the continued-fraction proof,
one can test every Q from 247 through 1748 with integer arithmetic. Set d = 2²⁶ and
P = 47003057. For A on either side of the interval [QP/d, Q(P+1)/d], put
Δ = max(QP − Ad, Ad − Q(P+1), 0). The minimum of Q⁴Δ³/d³ across denominators and
numerators occurs at A = 173, Q = 247 and exceeds 5. This proves the strict bound
for every real in the enclosure. Lean separately checks the prime prefix and the
two cylinder arguments for ρ. [Formal theorem](../RokickiConstant/General/ContinuedFractionBounds.lean)

The odd-period approximation theorem uses only the mean of the actual doubling orbit plus the odd-period arithmetic condition. Independent review checked the upper bound from the nearest integer, the two limiting arguments, the dyadic case q = 1 and the three-point orbit for q = 7. The two-cycle 1/3, 2/3 confirms why digit density alone does not yield the same conclusion for all q. [Odd-period proof](../RokickiConstant/General/OddPeriodApproximation.lean)

The characteristic-zero transfer and its application to the actual prime series passed a separate Lean 4.33 kernel replay of both modules. This includes the mixed powers F(X)ⁱF(Xᵏ)ʲ for k = pᵉ, 0 ≤ i < k and unrestricted j. The 4.36 kernel replay also passed for the grid approximation and even-character coefficient identities. [Prime-series theorems](external/CharacteristicZero.lean) · [Grid approximation](../RokickiConstant/General/GridApproximation.lean) · [Even-character sums](../RokickiConstant/General/CharacterBias.lean)

## Character-bias predictions

An independent odd-only NumPy sieve counted all 50847533 pairs starting below one billion in the sequence of primes coprime to five. All sixteen entries matched the command-line experiment, including the final pair crossing the cutoff. The two directed quadratic switches each occurred 13927994 times. Across the sixteen residue pairs the root-mean-square errors against the three cumulative models were 362810, 111933 and 63899 pairs. The modulo-five refined predictions match the ten published entries at each of the two cutoffs to their printed precision. Three last-digit discrepancies remain across the other published moduli, as recorded in the numerical study. [Comparison and commands](error-and-character-experiments.md#all-primes-below-one-billion)

## A small class-series certificate

For modulus five the first nine primes coprime to five have residues 2, 3, 2, 1, 3, 2, 4, 3, 4. Order the columns as F₁, F₂, F₃, F₄, XF₁, XF₂, XF₃, XF₄. Take their coefficients at exponents 1, 2, 3, 4, 5, 7, 8 and 9. The resulting integer matrix has determinant −1 by rational elimination. These nine primes thus suffice to rule out every homogeneous relation of degree at most one over any field. This explicitly tests the one-based exponent and the omission of the prime five. The Lean theorem treats unbounded degree. [Class-series proofs](../RokickiConstant/General/ClassSeries.lean)

The complete Lean 4.36 build and the original irrationality audit passed with the class-series module included. A separate kernel replay checked that module. In the 4.33 environment, a second replay checked both the general module and the specialization to the actual primes. The six class-series axiom reports contain only the usual three axioms. [Prime specialization](external/ClassSeries.lean)

## Character values and formal series

Both Lean versions checked the character-series proof on the research branch. The numerical-value theorem sums characters directly over the increasing primes coprime to q and works over any specified nonreal quadratic subfield of ℂ. The principal character sums to 1/(b−1). On 4.36 the original irrationality reports matched their baseline. On 4.33 all nine additional unconditional declarations reported only standard axioms. Separate kernel replays passed for both new core modules on both versions and for the prime specialization on 4.33. [Unconditional character statements](external/CharacterSeries.lean) · [Eight-prime checks at moduli five and seven](higher-order.md#character-sums-at-the-actual-inverse-integer-bases)

## Finite means and star discrepancy

The first five odd primes give 10110, so 2/3 < ρ < 3/4. The first three normalized errors in increasing order are 2ρ−1, ρ and 4ρ−2. Comparing the empirical distribution immediately before and after each jump gives D₃ = 2ρ−1. A kernel replay checked the general finite-sample module. A separate replay checked the first-crossing certificate, including its ordered prime table and its strict signs for every n from 1 through 2942. Both headline declarations of the certificate report only standard axioms. An independent sieve through 120000 enclosed each of the 2942 means using rational arithmetic. Every enclosure lay strictly on the claimed side of one half. [Finite-sample theorems](../RokickiConstant/General/FiniteErrorSample.lean) · [First crossing](FirstMeanCrossing.lean)

For the 50847533 odd primes below one billion, two implementations agreed on all 256 eight-bit word counts, the maximizing orbit index 21488264, its one-based rank 5645904, its first 64 bits and both rational endpoints for Dₙ. At this cutoff Dₙ = E₂₁₄₈₈₂₆₄ − 5645903/50847533, approximately 0.03070520711034318. The 62-test local suite includes this cutoff, independently generated small prime lists, the three-point example and the first mean crossing. The calculation uses successor primes beyond the cutoff to enclose the final sampled points. [Experiment and counting conventions](error-and-character-experiments.md#what-a-finite-sample-of-normalized-errors-retains)

## The prime series and the bit coordinates

For the first four primes 2, 3, 5, 7, the full weighted sum is 45/16. Keeping their two lowest bits gives 2, 3, 1, 3 and a sum of 33/16. The contribution of the leading prime and the low bits of these three odd primes is 23/16. The three digits of ρ contribute the remaining 5/8. In the infinite sum the low-bit contribution tends to 3/2. Direct integer arithmetic also checked the full reassembly on the first 401 primes. The Lean proof establishes absolute convergence from Chebyshev's prime-counting bound before passing to the limit in the number of bits. The degree bound for the family counts positive-index coordinates in a fixed field and includes a separate finiteness proof. [Reassembly](../RokickiConstant/General/ErdosPrimeSeries.lean) · [Coordinate hypotheses and degree bounds](external/CoordinateIndependence.lean)

The complete Lean 4.36 build passed with the coordinate and prime-series modules. Both modules passed separate kernel replays on 4.36 and 4.33. The 4.33 replays also checked the two unconditional wrappers from the project sources against the pinned external proof. The original irrationality audit matched the baseline.
