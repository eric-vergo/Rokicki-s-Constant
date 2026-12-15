# Rokicki’s constant research branch

The [research program](research/PROGRAM.md) defines the active goal, including the [least-nonresidue and Erdős 251 milestone](research/PROGRAM.md#6-least-quadratic-nonresidues-and-erdős-problem-251). The [theorem and evidence index](research/verified-program.md) lists the Lean statements, hypotheses, external mathematical inputs and numerical observations. The [transcendence investigation](research/transcendence.md) concerns the original number. The [numerical study](research/error-and-character-experiments.md) gives the prime cutoffs, counting conventions and commands for the bias and precision experiments.

The binary expansion begins with the odd prime three. In Lean, `rokickiDigit 0` is its bit and has weight one half. `Real.oeisA362583 N` is the integer formed by the first N odd-prime bits. The historical CLI argument to `scripts/rho.py` counts all primes, so its argument is N + 1.

## Local verification

Use the pinned Lean and Mathlib 4.36.0 environment from this directory. The default build includes the PNT target, which contains the prime number theorem in arithmetic progressions and the unconditional convergence rates.

```sh
lake build RokickiConstant Comparator RokickiConstantPNT
lake env lean research/AuditInherited.lean
lake env lean research/AuditExtensions.lean
lake env lean research/independent-check.lean
lake env lean -j1 -M 4200 research/FirstMeanCrossing.lean
lake env lean research/PrimeSeriesCertificate.lean
python3 -B -m unittest discover -s tests
```

Set `ROKICKI_SLOW_TESTS=1` on the Python test command to include the transition census and finite-discrepancy certificate below one billion. The `predict` command reproduces the model columns without sieving.

The full natural-boundary theorem uses an optional external proof. To check the combined theorem against Lean 4.36, run `python3 -B research/external/check-szego.py`. It retrieves twelve original source files at a fixed revision into the ignored build directory, checks their digests and compiles them unchanged. The script prints the axiom report for the theorem about the original F.

The classification for arbitrary weights and the extrema of the original truncation error have a separate unconditional check on Lean 4.33. Preparing that environment requires a large download on first use. Run `bash research/external/prepare-shiu.sh`, then `bash research/external/check-shiu.sh`. The latter audits nine classification and error declarations and seven discrepancy declarations against the pinned bounded-span prime theorem. A further check combines digit density one half and arbitrarily long zero runs in the same kernel. It uses this branch’s digit-density proof and the pinned upstream Wiener module. The same command checks six unconditional finite-automaton exclusions for the digit sequence and generating-series coefficients and three block-complexity theorems, including p(L) − 2L → +∞. Six class-series checks give independence over K(X) for every field K, with both prime enumerations, and identify the original modulo-four series coefficient by coefficient. [Class-series theorems](research/external/ClassSeries.lean)

Use `bash research/external/check-shiu.sh --check-order` to check the local
import order without Lean. The [regression test](research/external/test-shiu-order.sh)
also checks late, missing and duplicate inputs. For a clean run on the
prepared upstream dependencies use
`LEAN_NUM_THREADS=1 bash research/external/check-shiu.sh --fresh --with-christol`.
This builds project and Christol objects in a temporary directory, ignores
the shared adapter cache and deletes the private build on exit. The
optional Christol check retrieves any missing pinned sources. The script
elaborates the modules and checks the adapter axiom reports. Separate
stock kernel replay covers [selected modules](research/verified-program.md#6-external-formalizations).

The same check verifies nine character-value declarations, including independence at actual inverse integer bases over imaginary quadratic fields and formal independence in any characteristic. [Character-value theorems](research/external/CharacterSeries.lean)

The same local command checks the unconditional independence of the prime-bit coordinates, their finite-bit products, and the irrationality of each finite section of the Erdős prime series that retains at least two bits. The two-bit section is exactly 3/2 + ρ. [Coordinate family](research/external/CoordinateIndependence.lean) · [Erdős series assembly](RokickiConstant/General/ErdosPrimeSeries.lean)

The discrepancy results cover every nonprincipal character, including characters of order four and higher. [Classification](research/external/Shiu.lean) · [Discrepancy](research/external/RunDiscrepancy.lean) · [Joint density and run theorem](research/external/PrimeDigitInputs.lean)

Run `bash research/external/check-shiu.sh --with-christol` to check transcendence of the reduced generating series over 𝔽ₚ(X) for every prime p. This uses the same Lean 4.33 environment and compiles 16 digest-checked original source files at a separate pin. The audit covers Christol’s theorem, the general result for binary words with positive mean and long zero runs, and its unconditional specialization to the prime digits. The same command checks transcendence of F over K(X) for every characteristic-zero field K and excludes all inhomogeneous linear Mahler equations for prime-power bases. [Finite-field theorem](research/external/Christol.lean) · [Characteristic-zero theorems](research/external/CharacteristicZero.lean)

The [magnitude and phase plot](research/figures/digit-series.png) samples the open unit disk. Reproduce it with `python3 -B scripts/plot_digit_series.py` using NumPy and Matplotlib. The [3D surface](research/figures/digit-series-surface.png) uses height ln|F| and phase color. The [interactive surface](research/figures/digit-series-surface.html) rotates locally in a WebGL 2 browser. Regenerate them with `python3 -B scripts/plot_digit_surface.py` and `python3 -B scripts/interactive_digit_surface.py`.

## Checks by hand

1. The odd primes 3, 5, 7, 11 and 13 give bits `10110`. Their integer prefix is 22, so `22/32 < ρ < 23/32`. The race lead is one and the four gaps are 2, 2, 0 and 2 modulo four.
2. Run `python3 -B scripts/rho.py 400 60 --json`. Inspect the outward enclosure, the common truncated digits and the round-to-nearest certificate.
3. Run `python3 -B scripts/consecutive_primes.py errors --bits 2 --whole --range 0:1000000`. The four exact binary bins contain 16603, 22572, 22572 and 16749 starts, in that order.
4. For the quartic character modulo five with χ(2) = i, the consecutive primes 181 and 191 both have value 1, while 337 and 347 both have value i. The partial sum increases by 2 over the first pair and by 2i over the second. For runs of length L these increments become L and Li. A single slope cannot agree with both to bounded error as L grows.

5. All eight three-bit words occur. In lexicographic order their first primes are 89, 13, 29, 5, 11, 3, 7 and 199. For example, 89, 97 and 101 give 000, while 199, 211 and 223 give 111. This checks p(3) = 8 by hand.

6. Start at 1/7 and repeatedly double, keeping the fractional part. The three values 1/7, 2/7 and 4/7 have mean 1/3. The cycle starting at 3/7 has mean 2/3. Neither cycle can shadow the binary tail of ρ for a window proportional to N arbitrarily far out, since the mean of those tails tends to 1/2. [Odd-period proof](RokickiConstantPNT/OddPeriodApproximation.lean)

7. To see the obstruction to writing F(X) as a rational function of F(X²) and X, label a monomial F(X)ⁱF(X²)ʲ by i+2j. With i = 0 its label is even and with i = 1 its label is odd. In characteristic two these are powers of the same transcendental series. The Lean proof transfers their independence to characteristic zero. [Mixed powers](research/external/CharacteristicZero.lean)

8. Run `python3 -B scripts/consecutive_primes.py predict --mod 5 --at 10^9`. For the transition from residue 1 to residue 2 the refined integral gives 3773742.7. Compare that with the exact count of 3842263. [All sixteen counts and three models](research/error-and-character-experiments.md#all-primes-below-one-billion)
