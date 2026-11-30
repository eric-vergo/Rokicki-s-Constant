# Characters of higher order (Direction 1)

**Status.** Formalized, `sorry`-free, in `RokickiConstant/General/HigherOrder.lean`:

1. the linear case `S(n) = c·n + O(1)`, `c ≠ 0` complex, is impossible for **every** nonprincipal
   Dirichlet character;
2. for a character of **order 3**, the partial sums are unbounded, and even their real parts are;
   quantitatively, they are not `O(n^θ)` for any `θ < 1/3` (section 7);
3. for every order `m`, a *simultaneous* statement: the sums `S_{χ^j}` for `1 ≤ j ≤ m/2` are not
   all bounded;
4. the **cubic residue constants** (digit `k` records whether `p_k` is a cube modulo a prime
   `ℓ ≡ 1 (mod 3)`) are irrational, in every base.

For a single character of order `m ≥ 4` the method stops; section 4 says exactly where, what a
conditional version needs, and why non-squarefree orders such as `m = 4` are out of reach of the
method even conditionally.

### A prime-run proof for individual characters of every order

Fix a positive modulus and let χ be any nonprincipal complex Dirichlet character. Choose a reduced class where its value differs from χ(1) = 1. Shiu supplies runs of arbitrary length in each of the two classes. If Sχ(n) were always within C of a + cn, subtract the errors at the two ends of a length-L run in a class with value v. The triangle inequality gives L|v−c| ≤ 2C. Letting L grow forces c = v for both distinct values. Thus Sχ is unbounded and its distance from every affine function is unbounded. This proof applies to the actual enumeration starting at 2, including primes dividing the modulus. The finite initial contributions do not enter the subtraction.

The same argument works after taking any real projection on which the character assumes two distinct values. When χ² ≠ 1 this includes every nonzero real-linear projection of the complex plane onto a line. For a real nonprincipal character its imaginary part vanishes identically. These qualitative conclusions leave open the sharp growth rates for each projection. [Conditional 4.36 proof](../RokickiConstant/General/RunDiscrepancy.lean) · [Combined 4.33 statements](external/RunDiscrepancy.lean)

Notation: `p_0 = 2 < p_1 < …` are the primes (`Nat.nth Nat.Prime`), `χ` is a Dirichlet character
modulo `q`, `S_χ(n) = Σ_{k<n} χ(p_k)`, `G_ψ(s) = Σ_k ψ(p_k) p_k^{-s}` (`primePart ψ s`), and for
`re s > 1`

    log L(s, χ) = Σ_{j≥1} G_{χ^j}(j s) / j.                                         (1)

## 1. What is proved (Lean names)

All in namespace `DirichletCharacter` unless marked; `[NeZero q]` throughout.

| Statement | Lean |
|---|---|
| `‖G_χ(σ)‖` bounded on `1 < σ ≤ 2` for `χ ≠ 1` | `exists_norm_primePart_le` |
| `re(u·S_χ(n)) ≠ c·n + O(1)` for `u ∈ ℂ`, real `c ≠ 0` | `not_exists_abs_re_mul_sum_sub_mul_le` |
| `S_χ(n) ≠ c·n + O(1)`, complex `c ≠ 0` | `not_exists_norm_sum_sub_mul_le` |
| `Σ_{k<n} re χ(p_k) ≠ c·n + O(1)`, real `c ≠ 0` | `not_exists_abs_sum_re_sub_mul_le` |
| Split of (1) at `j = m`: `G_χ + (prime powers) = Σ_{j<m} G_{χ^j}(j s)/j + tailPart χ m s` | `primePart_add_primePowerPart_eq` |
| `tailPart χ m` holomorphic on `re s > 1/m`; `re → +∞` at `1/m⁺` if `χ^m = 1` | `differentiableOn_tailPart`, `tendsto_re_tailPart` |
| Engine: for a nonempty set `X` of nonprincipal `ψ` with `ψ^m = 1` and `0 ≤ θ < 1/m`, the sums `Σ_{ψ∈X} G_{ψ^j}`, `0 < j < m`, cannot all continue holomorphically to `re s > θ` | `not_forall_exists_differentiableOn_primePart_of_lt` (`θ = 0`: `not_forall_exists_differentiableOn_primePart`) |
| `χ^m = 1`, `χ ≠ 1`: the `S_{χ^j}`, `0 < j < m`, are not all bounded | `not_forall_exists_norm_sum_pow_le` |
| same with `0 < j ≤ m/2` only (`S_{χ^{m-j}} = conj S_{χ^j}`) | `not_forall_exists_norm_sum_pow_le_of_two_mul_le` |
| `χ^3 = 1`, `χ ≠ 1`: `Σ_{k<n} re χ(p_k)` unbounded | `not_exists_abs_sum_re_le_of_pow_three` |
| `χ^3 = 1`, `χ ≠ 1`: `S_χ(n)` unbounded | `not_exists_norm_sum_le_of_pow_three` |
| `χ^3 = 1`, `χ ≠ 1`, `θ < 1/3`: `S_χ(n) ≠ O(n^θ)`, also for `re S_χ` and for `Σ_{p<x} χ(p)` vs `x^θ` | section 7 |
| `χ^3 = 1`, `χ ≠ 1`: `k ↦ re χ(p_k)` not eventually periodic | `not_eventuallyPeriodic_re_apply_nthPrime` |
| digits `f(χ(p_k)) < b` with `f z ≠ f 1` for cube roots `z ≠ 1` give an irrational number | `irrational_tsum_of_pow_three` (and `'` for `f` injective on cube roots) |
| a cubic character exists modulo every prime `ℓ ≡ 1 (mod 3)` | `exists_ne_one_pow_three_eq_one` |
| for such `χ` and `a ≠ 0`: `χ(a) = 1 ↔ a` is a cube mod `ℓ` | `apply_eq_one_iff_exists_pow_three` |
| `Real.cubicResidueConstant ℓ b = Σ_k [p_k is a nonzero cube mod ℓ] b^{-(k+1)}` is irrational | `Real.irrational_cubicResidueConstant` |

Helpers: `Complex.logTail m z = -log(1-z) - Σ_{j<m} z^j/j` with `norm_logTail_le`
(`‖logTail m z‖ ≤ ‖z‖^m (1-‖z‖)^{-1}/m`), `Function.EventuallyPeriodic.exists_abs_sum_real_sub_mul_le`
(real-valued periodic sums are `c·n + O(1)`), `Filter.Tendsto.finsetSum_atTop`.

## 2. Proof ideas

**Linear case (every order).** The program planned a case split: `re c ≠ 0` through `|L|`, and
`re c = 0` through `arg L` with a lifting argument for `exp`. The formal proof avoids both. Let
`F(s) = G_χ(s) + (prime-power part)` on `re s > 1`, so `exp F = L(·, χ)`. Then `F' = L'/L`, and
`L'/L` is continuous on the compact segment `[1, 2]` because `L(·, χ)` is entire and has no zero
on `re s ≥ 1` (Mathlib's `LFunction_ne_zero_of_one_le_re`). The mean value inequality gives
`‖F(σ) - F(2)‖ ≤ max_{[1,2]} |L'/L|`, so `G_χ(σ)` stays bounded as `σ → 1⁺`
(`exists_norm_primePart_le`). This is the whole analytic input. If `‖S_χ(n) - c n‖ ≤ C`, take
`u = c̄`: then `re(c̄ S_χ(n)) = |c|² n + O(1)`, summation by parts gives
`re(c̄ G_χ(σ)) = |c|² Σ_k p_k^{-σ} + O(1)`, and the right side tends to `+∞` while the left is
bounded. One theorem with a twist `u` gives the complex case (`u = c̄`), the real-part case
(`u = 1`) and the imaginary-part case (`u = -i`).

**The order-`m` engine.** Cut (1) at `j = m`:
`log L(s, χ) = Σ_{j<m} G_{χ^j}(j s)/j + T_m(s)` with `T_m(s) = Σ_k logTail m (χ(p_k) p_k^{-s})`.
The tail converges absolutely for `re s > 1/m` (`‖logTail m z‖ ≤ ‖z‖^m/(1-‖z‖)` and
`‖z‖ ≤ p^{-re s} ≤ 2^{-re s} < 1`). If `χ^m = 1`, then `χ(p)^m = 1` for `p ∤ q`, and
`T_m(σ) = Σ_{p∤q} p^{-mσ}/m + O(Σ_p p^{-(m+1)/m})`, whose real part tends to `+∞` as `σ → 1/m⁺`
(`le_re_tailPart`). Now assume holomorphic `B_j` on `re s > 0` with `B_j = G_{χ^j}` on `re s > 1`,
`0 < j < m`. Then `Φ(s) = Σ_{j<m} B_j(js)/j + T_m(s)` is holomorphic on `re s > 1/m`, `exp Φ = L`
on `re s > 1`, hence on `re s > 1/m` (identity theorem), and `|L(σ, χ)| = exp(re Φ(σ)) → ∞` as
`σ → 1/m⁺`, contradicting continuity of `L` at `1/m`. The formal statement allows a finite set
`X` of characters and the product `Π_{ψ∈X} L(s, ψ)`; then only the *sums* `Σ_{ψ∈X} G_{ψ^j}` need
to continue.

**Order 3.** Take `X = {χ, χ²}`. Since `χ(p)³ = 1` for `p ∤ q`, `χ(p)² = χ̄(p)`, so `χ² = χ̄` on
the primes and `(χ²)² = χ`. Both `j = 1` and `j = 2` require the continuation of
`G_χ + G_χ̄ = 2 Σ_k re χ(p_k) p_k^{-s}`, which the Abel series provides as soon as
`Σ_{k<n} re χ(p_k)` is bounded. This is stronger than bounded `S_χ`, and it is exactly what the
cubic-residue digits need: the digit `[χ(p) = 1]` determines `re χ(p) ∈ {1, -1/2}`. The single
character version (`X = {χ}`) needs `S_χ` and `S_{χ²} = conj S_χ` bounded, i.e. only `S_χ`.

**Digits.** If the digit sequence `f(χ(p_k))` is eventually periodic and `f` separates `1` from
`ω, ω²`, then `re χ(p_k)` is eventually periodic (eventually `χ(p_k)` is a cube root of unity and
`re χ(p_k) = 1` or `-1/2` according to `f(χ(p_k)) = f(1)`), so `Σ_{k<n} re χ(p_k) = c n + O(1)`
with real `c`: `c = 0` contradicts the order-3 theorem, `c ≠ 0` the linear case. For the cubic
residue constant, `χ(a) = 1` iff `a` is a nonzero cube mod `ℓ` (proved through a generator of the
cyclic group `(ZMod ℓ)ˣ`: `χ(g)` is a primitive cube root of unity, so `χ(g^n) = 1` iff `3 ∣ n`).

## 3. Context: what is new here

As mathematics, unboundedness of `S_χ` for every nonprincipal `χ` is classical, by zeros:
bounded `S_χ` continues `G_χ` and `G_χ̄` to `re s > 0`, so (1) and its analogue for `χ̄` make
`L(·, χ)` and `L(·, χ̄)` zero-free on `re s > 1/2`; the functional equation then puts all
nontrivial zeros on `re s = 1/2`, where the `j ≥ 2` terms of (1) are still holomorphic (away
from `s = 1/2`), so there would be no nontrivial zeros except possibly `s = 1/2`, which the
Hadamard theory of the completed `L`-function forbids (Landau-type oscillation theorem; it even gives `S_χ = Ω(n^{1/2-ε})`). The linear case
follows from the prime number theorem in progressions. The point of the formal development is a
proof that uses neither zeros nor the prime number theorem, only that `L(·, χ)` is entire and
`L(1, χ) ≠ 0`, both in Mathlib. That proof covers orders 2 and 3, the linear case in all orders,
and the simultaneous statements; it does not cover a single character of order `≥ 4`.

## 4. Why order `m ≥ 4` fails with bounded `S_χ` alone

The engine needs every term `G_{χ^j}(j s)/j`, `0 < j < m`, of (1) holomorphic on (a neighbourhood
of the real segment in) `re s > 1/m`, i.e. `G_{χ^j}(w)` on `re w > j/m`. Bounded `S_χ` gives
`G_χ` and, since `S_χ̄ = conj S_χ`, `G_χ̄ = G_{χ^{m-1}}` on `re w > 0`. For `2 ≤ j ≤ m-2` (empty
exactly when `m ≤ 3`) nothing is known about `χ^j` beyond the Euler product: `G_{χ^j}(w)` is
`log L(w, χ^j)` minus terms holomorphic on `re w > 1/2`, so it continues to `re w > j/m` (with
`j/m < 1`) only through a holomorphic logarithm of `L(·, χ^j)` there, i.e. only if
`L(·, χ^j)` has no zeros on the relevant region. That is information about zeros, which the
method was designed to avoid. Note that `j` need not be coprime to `m`: for `m = 4` the obstacle
is `j = 2` (`χ²` quadratic), for `m = 5` it is `j = 2, 3` (`χ³ = conj χ²`).

**What the method gives for `m ≥ 4` (formalized).** Bounded `S_{χ^j}` for all `1 ≤ j ≤ m/2`
supplies all the needed continuations (`S_{χ^{m-j}} = conj S_{χ^j}`):
`not_forall_exists_norm_sum_pow_le_of_two_mul_le`. Example: for `χ` of order 5, `S_χ` and
`S_{χ²}` are not both bounded. If `2 ∣ m` or `3 ∣ m`, some `χ^j` with `j ≤ m/2` has order 2 or 3
and its sums are already known to be unbounded, so the simultaneous statement carries new
information only when `gcd(m, 6) = 1` (`m = 5, 7, 11, 13, 25, …`).

**A conditional version (not formalized; proof sketch).** Let `χ` have exact order `m ≥ 4`, and
assume `L(σ, χ^k) ≠ 0` for real `σ ∈ [k/m, 1]`, `2 ≤ k ≤ m-2`. Under bounded `S_χ`, continue each
`G_{χ^k}` along a thin simply connected neighbourhood of the real segment by
`G_ψ(w) = log L(w, ψ) - Σ_{i≥2} G_{ψ^i}(i w)/i`, recursively (stopping at `ψ ∈ {χ, χ̄}`, which are
given; the segments that occur for `ψ = χ^{ij}` are `(ij/m, 1]` with `ij < m`, covered by the
hypothesis). The principal character enters only through `G_{χ_0}(m s)`, and collecting its
coefficient over the recursion with Möbius inversion
`G_χ(s) = Σ_{i≥1} μ(i)/i · log L(i s, χ^i)` gives, as `σ → 1/m⁺`,

    log L(σ, χ) = (μ(m)/m) · log(mσ - 1) + C + o(1).                              (2)

If `μ(m) = -1` then `|L(σ, χ)| → ∞`; if `μ(m) = +1` then `L` would vanish at `1/m` to the
non-integral order `1/m`. Either way `L(·, χ)` is not analytic at `1/m`: contradiction. So
**for squarefree `m`, `S_χ` is unbounded provided `L(σ, χ^k) ≠ 0` on `[k/m, 1]` for
`2 ≤ k ≤ m-2`** (since `L(σ, χ̄^k) = conj L(σ, χ^k)` for real `σ`, half of these suffice). For
`m = 2, 3` the condition is empty and (2) is the formalized blow-up (`μ(2) = μ(3) = -1`). A
non-vanishing condition of this kind, at finitely many real points of finitely many
`L`-functions, is checkable numerically (and rigorously with interval arithmetic) for a given
character; see section 5.

**Non-squarefree `m`: the leading singularity cancels.** For `μ(m) = 0` the coefficient in (2)
vanishes, even under the zero-free hypothesis. For `m = 4` explicitly:
`G_{χ²}(2s)/2 = ½ log L(2s, χ²) - ¼ G_{χ_0}(4s) + …`, and the `-¼ G_{χ_0}(4s)` cancels the
divergent `+¼ G_{χ_0}(4s)` of the tail. In multiplicative form, bounded `S_χ` gives
`L(s, χ)² / L(2s, χ²) = exp(H(s))` with `H` holomorphic on `re s > 1/5`, and nothing blows up at
`s = 1/4`. So the method gives nothing for `m = 4, 8, 9, 12, …`, conditionally or not. (The
identity does force every zero `ρ` of `L(w, χ²)` with `re ρ > 2/5` to be a zero of `L(·, χ)` at
`ρ/2`; since about half of the zeros of `L(w, χ²)` have `2/5 < re ρ ≤ 1/2`, this would produce
`≫ T log T` zeros of `L(·, χ̄)` with real part `≥ 3/4` up to height `T`, contradicting classical
zero-density estimates. That route uses zeros and density theorems, neither of which is in Mathlib.)

## 5. Numerical sanity checks

Computed with `sympy` (primes) and `mpmath` (Hurwitz zeta); scripts in the session scratchpad,
not committed.

**Cubic character modulo 7** (`χ(3) = ω = e^{2πi/3}`, so `χ = 1` on `{1, 6}`, the cubes mod 7,
`χ = ω` on `{3, 4}`, `χ = ω²` on `{2, 5}`), first `10^5` primes:

| `n` | `p_n` | `re S` | `im S` | `\|S\|` | `\|S\|/√n` | `\|S\|/(√p_n / log p_n)` |
|---|---|---|---|---|---|---|
| 10 | 29 | -1.50 | -0.87 | 1.73 | 0.548 | 1.08 |
| 100 | 541 | -3.00 | -3.46 | 4.58 | 0.458 | 1.24 |
| 1000 | 7919 | -3.00 | -3.46 | 4.58 | 0.145 | 0.46 |
| 10^4 | 104729 | -13.50 | 11.26 | 17.58 | 0.176 | 0.63 |
| 5·10^4 | 611953 | -30.50 | -16.45 | 34.66 | 0.155 | 0.59 |
| 10^5 | 1299709 | 43.50 | -6.06 | 43.92 | 0.139 | 0.54 |

`max_{n≤10^5} |S(n)| = 81.96` (at `n = 96898`); `re S` ranges over `[-61.5, 80.0]` and changes
sign 1819 times; residue classes mod 7 are hit `16677, 16649, 16685, 16630, 16673, 16685` times
(classes `1, …, 6`). The growth is consistent with the expected `√p_n / log p_n` scale, and there
is no visible bias: `re S < 0` for 63.7% and `im S < 0` for 53.6% of `n ≤ 10^5`, compared with
100% for the Legendre symbol mod 7 (`S(10^5) = -87`), which has the Chebyshev bias. This matches
the theory: the bias of a character sum comes from the `j = 2` term `G_{χ²}(2s)/2` of (1), which
for a quadratic `χ` is `G_{χ_0}(2s)/2` (a constant-sign term) and for a cubic `χ` is
`G_χ̄(2s)/2`, oscillating with mean zero. First 40 digits of the base-2 cubic residue constant of
`ℓ = 7`: `0000010001001100000100101000011001000010`.

**Real-zero condition of section 4** (non-rigorous scan, 200 points per segment):

| character | needs | `min \|L(σ, ψ)\|` on the segment |
|---|---|---|
| order 5 mod 11, `ψ = χ²` | `σ ∈ [2/5, 1]` | 0.333 (at `σ = 0.4`) |
| order 5 mod 11, `ψ = χ³` | `σ ∈ [3/5, 1]` | 0.451 (at `σ = 0.6`) |
| order 6 mod 7, `ψ = χ²` | `σ ∈ [1/3, 1]` | 0.222 (at `σ = 1/3`) |
| order 6 mod 7, `ψ = χ³` (quadratic) | `σ ∈ [1/2, 1]` | 1.147 (at `σ = 1/2`) |
| order 6 mod 7, `ψ = χ⁴` | `σ ∈ [2/3, 1]` | 0.404 (at `σ = 2/3`) |

So, granting a rigorous version of this scan, the partial sums of the order-5 character mod 11 and
of the order-6 character mod 7 are unbounded by the conditional argument (`μ(5) = -1`,
`μ(6) = +1`).

## 6. Questions for the Euler-product approach

1. **Formalize order `m ≥ 4`.** Two routes: (a) the conditional theorem of section 4, which needs
   holomorphic logarithms along real segments (`log L(w, ψ)` on a simply connected zero-free
   neighbourhood) plus a certified real-zero check for a specific character; it covers squarefree
   `m` only. (b) The classical zero argument of section 3, which covers every `m` but needs the
   functional equation (in Mathlib for primitive characters) and the existence of nontrivial zeros
   (Hadamard factorization of an entire function of order 1, not in Mathlib).
2. **Imaginary parts for order 3.** `im S_χ = c n + O(1)` with `c ≠ 0` is excluded (twist
   `u = -i`), but *bounded* `im S_χ` is not: the relevant product is `L(s, χ)/L(s, χ̄)`, and its
   `j = 3` terms cancel (`χ³ - χ̄³ = 0` on the primes), so there is no blow-up at `1/3`. Bounded
   `im S_χ` forces only `L(·, χ)/L(·, χ̄)` to be zero-free on `re s > 1/2`, i.e. the zeros of
   `L(·, χ)` there to be symmetric under conjugation. Consequently the irrationality of digit
   sequences that distinguish `ω` from `ω²` but not `1` from `ω` is open by this method.
3. **Rates.** Done for order 3: `S_χ ≠ O(n^{1/3-ε})` without zeros (section 7). Open: any
   zero-free improvement of the exponent `1/3` (the method cannot give one, see section 7).
4. **Prime-power moduli and non-squarefree orders.** What quantitative bound can this approach give for a single
   character of order 4? Section 4 shows the blow-up method cannot work; the multiplicative
   identity `L(s, χ)² / L(2s, χ²) = exp(H(s))` on `re s > 1/5` is the precise residual
   information.
5. **Other cubic constants.** Mathlib's `MulChar.exists_mulChar_orderOf` gives characters of every
   order `n ∣ ℓ - 1` modulo a prime `ℓ`; the cubic residue constant is the first instance beyond the
   quadratic one. For order 5 or 7 residue symbols, irrationality would follow from the
   conditional theorem of section 4 (squarefree orders). The classification by prime runs already settles irrationality for each rational encoding that varies on the units.

## 7. Quantitative version

**Theorem (formalized).** Let `χ` be a nonprincipal Dirichlet character with `χ³ = 1` and let
`θ < 1/3`. Then there is no `C` with `|Σ_{k<n} re χ(p_k)| ≤ C n^θ` for all `n`; a fortiori
`S_χ(n) = Σ_{k<n} χ(p_k)` is not `O(n^θ)`, i.e. `S_χ(n) ≠ O(n^{1/3-ε})` for every `ε > 0`. The
same holds on the `x`-scale: `Σ_{p<x} χ(p)` is not `O(x^θ)`.

| Statement | Lean (namespace `DirichletCharacter`) |
|---|---|
| no `C` with `\|Σ_{j≤k} re χ(p_j)\| ≤ C p_k^θ` (prime scale, the core) | `not_exists_abs_sum_succ_re_le_nthPrime_rpow_of_pow_three` |
| no `C` with `\|Σ_{k<n} re χ(p_k)\| ≤ C n^θ` | `not_exists_abs_sum_re_le_rpow_of_pow_three` |
| no `C` with `‖S_χ(n)‖ ≤ C n^θ` | `not_exists_norm_sum_le_rpow_of_pow_three` |
| `S_χ ≠ O(n^θ)`; `S_χ ≠ O(n^{1/3-ε})`; `re S_χ ≠ O(n^θ)` | `not_isBigO_rpow_of_pow_three`, `not_isBigO_rpow_one_third_sub_of_pow_three`, `not_isBigO_sum_re_rpow_of_pow_three` |
| no `C` with `‖Σ_{p<x} χ(p)‖ ≤ C x^θ`; `Σ_{p<x} χ(p) ≠ O(x^θ)` | `not_exists_norm_sum_primesBelow_le_rpow_of_pow_three`, `not_isBigO_primesBelow_rpow_of_pow_three` |

All hypotheses: `χ ≠ 1`, `χ ^ 3 = 1`, `θ < 1 / 3` (any real `θ`; negative `θ` is reduced to
`θ = 0` through `max θ 0`).

**Proof.** The bounded proof of section 2 with the Abel series of Direction 2
(`Oscillation.lean`): `|Σ_{j≤k} re χ(p_j)| ≤ C p_k^θ` makes the Abel series of `χ + χ²`
(`= 2 re χ` on the primes) holomorphic on `re s > θ` and equal to `G_χ + G_{χ²}` on `re s > 1`.
The engine now takes this exponent as a parameter: continuation of the `j < m` terms to
`re s > θ` with `0 ≤ θ < 1/m` suffices, since then `B_j(js)` is holomorphic on `re s > 1/m` and
*continuous at `1/m`* (`1/m > θ`), while the tail blows up there. The bounded theorems are the
case `θ = 0` of the same lemma (`not_forall_exists_differentiableOn_primePart` and
`not_exists_abs_sum_re_le_of_pow_three` are now one-line corollaries), so there is one proof.

**Why `1/3`.** The `j = 3` term `Σ_p χ(p)³ p^{-3s}/3 = Σ_{p∤q} p^{-3s}/3` of (1) is the first
term the hypothesis does not control, and it is the first singularity the method sees: it diverges
at the real point `s = 1/3`. The hypothesis continues the `j = 1, 2` terms past `1/3` exactly when
`θ < 1/3`; at `θ = 1/3` the Abel series is no longer known to be continuous at `1/3` and the
argument breaks.

**Comparison with the quadratic case.** For quadratic `χ`, `χ² = χ_0` on the primes, so already
the `j = 2` term `Σ_{p∤q} p^{-2s}/2` diverges, at `1/2`: Direction 2 gives `S_χ ≠ O(n^{1/2-ε})`.
For cubic `χ` the `j = 2` term is `G_χ̄(2s)/2`, which oscillates and is continued by the hypothesis
itself, and the first principal power is `χ³ = χ_0`; hence `1/3`. In general the method can only
reach the exponent `1/m` for order `m` (the first `j` with `χ^j = χ_0`), and for `m ≥ 4` it does
not reach anything (section 4).

**What is expected to be true.** For every nonprincipal `χ`, classically through zeros,
`Σ_{p≤x} χ(p) = Ω(√x / log x)`: `L(s, χ)` has (infinitely many) nontrivial zeros, all with
`re ρ ≤ 1` and some with `re ρ ≥ 1/2`; the explicit formula
`Σ_{n≤x} Λ(n) χ(n) = -Σ_ρ x^ρ/ρ + …` and a Landau-type argument give `Ω(x^{β-ε})` for a zero with
real part `β ≥ 1/2` (and `Ω(√x)` for `Σ Λχ` on GRH), whence `Ω(√x / log x)` for the prime sum by
partial summation. Numerically (section 5) `|S_χ(n)|` tracks `√p_n / log p_n`. Our `1/3` is
weaker because the zero-free method sees only the singularity of `log L` on the real axis
forced by the principal power `χ³ = χ_0`, never the zeros of `L(·, χ)`, which sit at
`re s = 1/2` (or further right).

**Digit corollary (not formalized).** For a prime `ℓ ≡ 1 (mod 3)` and `d_k = [p_k` is a nonzero
cube mod `ℓ]` (the digits of `Real.cubicResidueConstant ℓ b`), `re χ(p_k) = (3 d_k - 1)/2` for
`p_k ≠ ℓ`, so `Σ_{k<n} re χ(p_k) = (3/2)(#{k < n : d_k = 1} - n/3) + O(1)`. Hence the number of
cubic residues among the first `n` primes is not `n/3 + O(n^θ)` for any `θ < 1/3`. This follows
from `not_isBigO_sum_re_rpow_of_pow_three` and the per-digit identity, but it is not a one-line
corollary in Lean (the per-digit identity, cf. `Real.irrational_cubicResidueConstant`, takes some
bookkeeping), so it is not stated.

## Linear independence of the class series over rational functions

Let K be any field. Write Fₐ(X) = ∑ₙ₌₁^∞ [sₙ ≡ a (mod q)]Xⁿ for the prime sequence restricted to the units modulo q. Choose one reduced class u. Then 1 and the Fₐ with a ≠ u are linearly independent over K(X), inside K((X)). All relations among 1 and the full family over K(X) are generated by ∑ₐFₐ = X/(1−X). The proof uses only runs of every length in each class. It applies in positive characteristic as well.

To see this, suppose H = ∑ₐ≠ᵤ Pₐ(X)Fₐ(X) is rational for a nonzero polynomial coefficient family, after clearing denominators. Divide all the Pₐ by the largest common power of X−1. The resulting H is still rational and Pᵥ(1) ≠ 0 for some class v. Put D = max deg Pₐ over the nonzero entries. Within a run of class c, after skipping the first D indices, the coefficient of H is 0 for c = u and equals P𝚌(1) for c ≠ u. Hence H has arbitrarily long zero runs arbitrarily far out and nonzero coefficients arbitrarily far out. A rational power series with denominator nonzero at zero satisfies a fixed linear recurrence after the numerator ends. A zero block of length at least the denominator degree (and at least one) then forces every subsequent coefficient to vanish. This contradicts the nonzero blocks from v. A rational power series always admits such a denominator by canceling any common power of X. Finally, eliminating Fᵤ using the displayed geometric sum gives the assertion for the full family.

Over ℂ the same statement for character series follows by the invertible character table of the finite group of units. The series of the principal character is X/(1−X). The constant 1 together with all the nonprincipal character series is linearly independent over ℂ(X). In particular, for the quartic character modulo five, the series of the real and imaginary parts of its coefficients and the constant 1 are linearly independent over ℂ(X). The argument concerns formal series; evaluation at a specified real argument needs its own proof.

There is a shorter route to the same theorem that avoids a recurrence argument. First prove **the full family of class series without the extra element 1 is linearly independent over K(X)**. Clear denominators in a hypothetical homogeneous relation ∑PₐFₐ = 0, and divide all polynomial coefficients by their greatest common power of X−1. Since formal Laurent series form a field, the resulting family still gives a homogeneous relation. At least one surviving Pᵥ has Pᵥ(1) ≠ 0. Inside a run of v longer than all coefficient degrees, the coefficient of this relation is exactly Pᵥ(1), a contradiction. This works over every field, even if its characteristic divides the number of classes. Finally, ∑Fₐ = X/(1−X) is nonzero in K(X). Replacing any one Fₐ in this independent family by 1 is an invertible change of basis over K(X). For the original digit series use F₃ with modulus four. Lean checks the coefficient identity, the homogeneous independence theorem, the omitted-class statement and the specialization under the prime-run hypothesis. Lean 4.33 checks the actual prime series with the pinned prime-run theorem. The full family theorem allows an arbitrary alphabet and an injectively indexed subfamily whose individual symbols have runs of every length. [Class-series proofs](../RokickiConstant/General/ClassSeries.lean)

For the separate enumeration of all primes starting at 2, Lean checks homogeneous independence of the unit-class series. Their sum has a finite correction: subtract the monomials at the indices of the prime divisors of q from X/(1−X). This rational function is nonzero because a finite correction leaves every sufficiently late coefficient equal to one. The omitted-class statement for this enumeration follows on paper. The checked omitted-class statement above uses primes coprime to q.

## Bias coefficients for even characters of prime modulus

Let p be prime, φ = p−1 and λ = log(2π/p). For a Dirichlet character with χ(−1) = 1, every fiber A of χ on the reduced classes satisfies −A = A. Consider the coefficients c₁ and c₂ in the conjectural Lemke Oliver–Soundararajan expansion for two consecutive prime residues. For any two such fibers A and B,

    ∑_{a ∈ A, b ∈ B} c₂(a,b) = λ (|A||B| − φ |A ∩ B|)/2
                              = λ ∑_{a ∈ A, b ∈ B} c₁(a,b).

The paper gives c₂(a,a) = (1−φ)λ/2 for prime modulus and c₂(a,b)+c₂(b,a) = λ for distinct residues. Its reversal symmetry gives c₂(−a,−b) = c₂(b,a). Replacing both indices by their negatives on A × B therefore preserves the sum and interchanges the arguments. Averaging the two versions gives the formula. Lean checks the finite sum and the sign invariance of even character fibers, with the three identities on c₂ as explicit premises. The asymptotic prediction for observed primes is conjectural. [Lemke Oliver and Soundararajan, Main Conjecture and equations (1.1)–(1.2)](https://arxiv.org/pdf/1603.03720) · [Lean coefficient identity](../RokickiConstant/General/CharacterBias.lean)

For the quadratic character modulo five, both fibers have two elements. Dividing by φ² = 16 gives a c₂ coefficient of −λ/8 for each repeat cell and +λ/8 for each switch cell. The quartic character with χ(2) = i has χ(−1) = −1, so its individual fibers distinguish signs.

### Two classes, including odd quadratic characters

For a prime p, take **any** partition of the reduced residues into A and B. Write a = |A|, b = |B|, φ = p−1 and λ = log(2π/p). In the predicted shares, the coefficients of 1/log x for A→A and B→B both equal −abλ/(2φ²). For each direction across the partition the coefficient is +abλ/(2φ²). This includes every quadratic character at an odd prime, even when χ(−1) = −1.

The diagonal block A × A is invariant under interchanging its indices. Equations (1.1)–(1.2) therefore give its coefficient sum as (a² − φa)λ/2. The A→B sum is its negative because the rows of the full coefficient matrix sum to zero. To check that cancellation in the paper's expression (2.20), put the reduced residues in increasing order around a circle. For fixed starting class, let j count the classes strictly between the start and the endpoint in the forward direction. The endpoint equal to the start closes the full circle and has j = φ−1. As the endpoint varies, j runs over 0 through φ−1 once. The contribution of the forward distance cancels between the two terms involving ε and B in (2.20). The remaining rank term is ((φ−1)/2−j)/φ. The rest is a matrix with its row and column means subtracted and its overall mean added. Each part has exactly zero row sum. Lean checks the rank expression, the row sums, and the binary partition identity with its symmetric-coefficient premise. The identification with (2.20) is the substitution above. [Lemke Oliver and Soundararajan](https://arxiv.org/pdf/1603.03720) · [Finite-sum proof](../RokickiConstant/General/CharacterBias.lean)

For quadratic characters the two fibers have size φ/2, so the predicted total repeat share through second order is 1/2 − (log log x + λ)/(4 log x). The secondary correction increases the predicted repeat count for p = 7 and 13 and decreases it for p = 3 and 5. Its sign alone does not determine whether a finite prediction improves. The table compares cumulative-asymptotic differences against counts from two independent sieves. A transition belongs to the interval of its first prime, and the prime equal to p is skipped.

| Modulus | First-prime range | Observed repeats | Leading prediction | With secondary term |
|---:|---|---:|---:|---:|
| 3 | [0, 1000000) | 32822 | 35577.8 | 34525.9 |
| 3 | [1000000, 2000000) | 30102 | 32079.9 | 31233.0 |
| 5 | [0, 1000000) | 33819 | 35577.8 | 35252.7 |
| 5 | [1000000, 2000000) | 30647 | 32079.9 | 31818.2 |
| 7 | [0, 1000000) | 35525 | 35577.8 | 35731.5 |
| 7 | [1000000, 2000000) | 32084 | 32079.9 | 32203.7 |
| 13 | [0, 1000000) | 36102 | 35577.8 | 36612.3 |
| 13 | [1000000, 2000000) | 32334 | 32079.9 | 32912.8 |

Reproduce a row with `python3 -B scripts/consecutive_primes.py transitions --mod 7 --classes quadratic --range 0:1000000 --range 1000000:2000000 --json`. Sum the two equal-label cells in each range.

### Longer character words

There is a further deduction on paper from the same Main Conjecture. Let the image of an even character have t elements, or take any quadratic character at an odd prime and set t = 2. The binary partition result supplies the pair coefficients for an odd quadratic character. Each value in the image has exactly φ/t preimages. Fix a word of r ≥ 2 values in the image and let Eⱼ count the pairs of equal entries exactly j positions apart. Relative to the uniform word share t^(−r), the conjectured coefficients are

    C₁ = ((r−1) − t E₁)/2,
    C₂ = λ C₁ + (1/2) ∑_{j=2}^{r−1} ((r−j) − t Eⱼ)/(j−1).

To see this, average the formula in the paper over all residue words lifting the character word with equal weight. For each adjacent pair, the calculation above gives λ times its first-order coefficient. At a larger lag, two residues coincide with conditional probability t/φ if their labels agree, and zero if the labels differ. Summing over starts and lags gives the second term. For the quadratic character modulo five the two length-three words with alternating and constant labels both have E₂ = 1. Their lag-two correction is −1/2 in each case, despite their opposite adjacent biases. A numerical check against direct summation over the residue classes gives agreement within 8.0·10⁻¹⁷ in the absolute second-order word shares for every quadratic word of lengths two through five at p = 3, 5, 7 and 13. The formalization target is the finite lift-count identity for every word length.

### Character sums at the actual inverse integer bases

For the numerical values at 1/b, b ≥ 2, Lean checks the following classification. Let K be an imaginary quadratic field in ℂ, and let Cₐ be the real class constants for the primes coprime to q. Then the full family of Cₐ is linearly independent over K. Indeed it is independent over ℚ by the checked classification of rational relations. Fix a nonreal θ with K = ℚ + ℚθ. In a relation write the coefficients as xₐ + yₐθ with xₐ,yₐ rational. Taking imaginary parts first gives ∑yₐCₐ = 0. This forces all yₐ to vanish, and then the real relation forces all xₐ to vanish.

Consequently any family of distinct K-valued Dirichlet characters gives K-linearly independent complex numbers Zχ = ∑ₐ χ(a) Cₐ at the same inverse base. Dedekind's independence of distinct characters on the unit group supplies the last step. The principal character gives 1/(b−1) and can be replaced by 1. For any K-valued weight w, the value ∑w(a) Cₐ belongs to K exactly when w is constant, by subtracting the appropriate multiple of the principal character. This covers every quartic character in ℚ(i), and every cubic or sextic character in ℚ(√−3), including imprimitive characters. The proof uses that the Cₐ are real. A cyclotomic field with real subfield larger than ℚ requires further input. The unconditional Lean 4.33 statements take characters with values in the indicated subfield, including the two explicit fields generated by i and i√3. They impose no primitivity condition. Applying them to a character initially given as complex-valued requires identifying its values with elements of the indicated subfield. The formal-function proof applies Mathlib's `linearIndependent_monoidHom` over K(X) to characters of the unit group and composes with the injective map taking indicators to the class series. It works for every coefficient field. [Actual prime character theorems](external/CharacterSeries.lean)

#### Rational coordinate rank of one character

Let χ have exact order h > 1, let K = ℚ(ζₕ), and choose any rational basis of K. Write each χ(pₙ) in that basis, with p₀, p₁, … the successive primes coprime to the modulus. Read each coordinate as a real series with weights b⁻⁽ⁿ⁺¹⁾ for an integer b ≥ 2. These φ(h) real series together with 1 are linearly independent over ℚ. The basis coordinates refer to the individual character values at the primes. Real and imaginary parts of the resulting complex series can involve algebraic coefficients.

A rational relation would give a rational linear functional on K whose value on every character weight is constant, by the rational weight classification. The image on units is cyclic of order h and consists of all h-th roots of unity. Every unit class occurs among the coprime primes. Multiplication by any nontrivial character value permutes the multiset of values on the units, so their sum is zero. Applying the functional to that sum gives zero for the common value. The roots span K, hence the functional and the remaining constant coefficient both vanish.

The Lean declarations are `External.characterCoordinateRank`, `card_characterCoordinatesWithOne`, and `External.character_range_coprimePrime_eq_roots` in namespace `RokickiConstant`. For a complex-valued input, `External.exists_complexCharacterCoordinateRank` restricts χ to the embedded field generated by exp(2πi/h), preserving the exact order and the value at every residue, including nonunits. The conductor may be a proper divisor of the modulus. Run `bash research/external/check-shiu.sh` on the prepared local 4.33 pin for the closed prime statements.

For a hand check beyond the quartic case, 2 generates the units modulo 11. Send 2 to a primitive fifth root ζ and take the basis 1, ζ, ζ², ζ³. The first eight coprime primes are 2, 3, 5, 7, 13, 17, 19, 23. Their exponents of ζ are 1, 3, 4, 2, 1, 4, 3, 0. Stream i for 0 ≤ i ≤ 3 places +1 at exponents i, −1 at exponent 4, and zero elsewhere. Substituting ζ⁴ = −1−ζ−ζ²−ζ³ gives the four base-two partial sums (−35, 100, −20, 30)/256. Each omitted coordinate tail has absolute value at most 1/256. The exact-order existence and rank statement is `External.exists_characterCoordinateRank_five_mod_eleven`.

#### Traces of the conjugate-power values

Let χ be any complex character of exact order h>1 modulo q, including an imprimitive
character, and let K=ℚ(ζₕ) inside ℂ. Enumerate the primes coprime to q starting at n=0.
For each β in a rational basis of K form the real reading with digit Tr(βχ(pₙ))
and weight b⁻⁽ⁿ⁺¹⁾. These φ(h) readings and 1 are rationally independent: they are
the rational-coordinate readings for the trace-dual basis. If σₜ maps ζₕ to ζₕᵗ, then

$$
T_β = \sum_{t\in(\mathbb Z/h\mathbb Z)^\times} σ_t(β)\,Z_{χ^t}.
$$

The trace formula is applied to each finite character coefficient. The finite sum of
embeddings can then be exchanged with the convergent prime sums. If every numerical
Z_{χᵗ} belonged to K, then all these φ(h)+1 independent numbers would belong to the
φ(h)-dimensional field K. Hence at least one primitive-power reading is outside K.
This conclusion leaves open which reading it is and whether any is transcendental.
[Trace identity and rank](CharacterTraceRank.lean) · [Closed complex-character theorems](external/CharacterTraceRank.lean)

For q=11 use the single character χ(2)=ζ=exp(2πi/5) and the basis 1,ζ,ζ²,ζ³.
The trace reading Tⱼ at β=ζʲ has digit 4 whenever χ(p)=ζ⁻ʲ and −1 otherwise.
For a direct hand check at p=2 its four digits are −1,−1,−1,−1; at p=3 they are
−1,−1,4,−1. The four rows of weights on Zχ,Zχ²,Zχ³,Zχ⁴ are
(ζʲ,ζ²ʲ,ζ³ʲ,ζ⁴ʲ), for j=0,1,2,3. Their four real values together with one have
rank five. Ordinary complex conjugation commutes with each prime sum, sending
Zχ to Zχ⁴ and Zχ² to Zχ³. The field K is closed under this conjugation, so
**at least one of Zχ and Zχ² is outside ℚ(ζ₅)** for every integer base b≥2.
The same explicit character works at every base.
[Character and power basis](CharacterTraceFive.lean) · [Conjugation](CharacterTracePairs.lean) · [Closed example](external/CharacterTraceRank.lean)

#### Sums of actual complex character readings

Write Zψ for the complex series with digit ψ(pₙ) and weight b⁻⁽ⁿ⁺¹⁾. For a complex character χ of order h and each divisor e of h, sum Zχʲ over 0 ≤ j < h with χʲ of exact order e. These τ(h) orbit sums are real and linearly independent over ℚ. The e = 1 sum is 1/(b−1), so it can be replaced by 1. Every other sum is irrational. For h = 8 the orders are 1, 2, 4, 8 and the corresponding exponent sets are {0}, {4}, {2,6}, {1,3,5,7}.

The digit of each orbit sum at a unit is an integer. First sum over the subgroup of powers killed by exponent e. A nontrivial evaluation character sums to zero there and a trivial one sums to the subgroup size. Subtract the sums for proper divisors to recover the exact-order contribution. A rational relation among readings then gives a vanishing rational coefficient on each unit class. Distinct characters are independent as functions on the units, forcing every orbit coefficient to vanish.

For h = 5, powers four and three are respectively the complex conjugates of powers one and two. Thus 2 Re(Zχ + Zχ²) is irrational. For the character modulo 11 above its orbit digit is 4 at ±1 and −1 at every other unit. The first twelve coprime primes give the base-two partial sum −4015/4096. The order-five character induced modulo 22 takes zero at 2, so the prime enumeration now skips 2 as well as 11. The corresponding twelve-term sum is −1965/2048. The unconditional declarations are `External.characterOrbitRank`, `External.irrational_re_characterOrbitReading`, and `External.irrational_two_mul_re_character_add_square` in `research/external/CharacterOrbitRank.lean`.

For the whole modulus, index the readings by cyclic subgroups of the full character group. For each subgroup sum Zχ over precisely its generators. This yields one rationally independent real number per subgroup, with integer digit weights on every unit. The trivial subgroup contributes 1/(b−1). Two subgroups of the same order contribute distinct independent readings. The closed declarations are `External.characterGeneratorRank` and `External.characterGeneratorRank_sixteen`.

The converse holds for pointwise weights. Given rational coefficients cχ on the full dual, the weight ∑χ cχχ(u) is rational at every unit u exactly when cχ is constant on the generators of each cyclic subgroup. For necessity, finite Fourier inversion writes cχ times the number of units as a sum of rational weights times inverse character values. In the cyclotomic field of χ, an automorphism carries each value to the chosen coprime power and fixes the rational coefficient. Fourier inversion for the new generator therefore gives the same coefficient. Sufficiency follows from the integer generator sums. This classifies pointwise rational weights; a numerical equality among complex prime series alone does not provide the pointwise premise. See `characterRationalWeightClassification` in `research/CharacterRationalWeights.lean`.


Modulo 16 the full dual is isomorphic to the unit group C₂ × C₄, so the eight characters split into six generator sets. To check the count using units, these are {1}, {7}, {9}, {15}, {3,11}, {5,13}. Raising members of each pair to the third power exchanges them. The two order-four subgroups contain different pairs of generators and both contain the involution 9. The identification of the dual with the units is noncanonical; the subgroup count and the six-term independence statement hold for the character group itself.

#### Native series at different moduli

Fix a base b ≥ 2 and choose any common multiple Q of the native moduli. For a native modulus q, let e count the prime factors of Q absent from q, and let P(q,w) be the native prefix through the primes at most Q. Pull w back to W on the units modulo Q. The exact identity is C(q,w) = P(q,w) + b⁻ᵉ(C(Q,W) − P(Q,W)). Past Q the native list has precisely e additional positions. Consequently a finite rational combination with coefficients cᵢ is rational exactly when ∑ᵢ cᵢ b^(−eᵢ) Wᵢ is constant on the common unit group. This also gives an affine relation when an imprimitive character and its inducing character are read at different native moduli. One and the native signed readings of all primitive nonprincipal rational characters form a single rationally linearly independent family. Each finite support of a proposed relation uses its own common multiple. Their lifts are distinct because level change preserves the conductor. These closed results are `External.exists_sum_nativePrimeReadings_eq_ratCast_iff` and `External.allPrimitiveRationalCharacter_nativeQuadraticRank` in `research/external/CommonModulusRelations.lean`.

For an explicit example take b = 2, Q = 20, the original digit modulo four, and the nonsquare digit modulo five (residues 2 and 3). The common primes through 20 are 3, 7, 11, 13, 17, 19. The native modulus-four sequence inserts 5 in second position, while the native modulus-five sequence inserts 2 in first position. Both common readings therefore acquire a factor of 1/2. The native and common prefixes are 89/128 and 57/64 for the original digit, and 59/64 and 27/32 for the nonsquare digit. Subtracting half the common prefix gives offsets 1/4 and 1/2. On the common units 1, 11 and 17 the two weights give (0,0), (1,0) and (0,1), respectively. Their linear combination can be constant only if both coefficients vanish. Thus 1, ρ, and the modulo-five nonsquare reading are rationally linearly independent. The checked fixture is `fourFive_commonOffsets`, and the prime theorem is `External.linearIndependent_rokickiConstant_fiveNonsquare`.

The joint classification also holds for actual complex generator sums with different native moduli. Lift each cyclic character subgroup to the full dual at a common multiple Q. For each nontrivial lifted subgroup S, add the scaled coefficient cᵢ/b^(eᵢ) over precisely those native subgroups lifting to S. A finite rational combination of their native generator readings is rational exactly when all these totals vanish. Lifting preserves the generators bijectively and the integer digit weights on the common units. The rational prefix shifts and the trivial subgroup contribute only to the resulting rational value. The exact theorem is `External.exists_sum_nativeGeneratorReading_eq_ratCast_iff` in `research/external/CommonModulusGenerators.lean`.

In the order-five modulo-eleven example, passing to modulus 22 removes the first prime 2, at which the orbit weight is −1. Thus the base-two readings satisfy S₁₁ = −1/2 + S₂₂/2. Multiplying by two and subtracting the induced reading gives the integer −1. This relation uses the same lifted cyclic subgroup and exhibits the required cancellation of scaled coefficients.






For a hand check at b = 2, take the character modulo five sending 2 to i. The first eight primes coprime to five are 2, 3, 7, 11, 13, 17, 19 and 23. Their partial sum is 7/128 + (91/256)i. For modulus seven, let ζ = (1+i√3)/2 and send 3 to ζ. Now the first eight primes are 2, 3, 5, 11, 13, 17, 19 and 23. Their partial sum is (−103 + 147ζ)/256, using ζ² = ζ−1. In each case the omitted terms have total magnitude at most 1/256.

### Reading a quartic character one prime at a time

At b = 2 a single complex quartic-character value Z determines the entire stream χ(sₙ). Set U = (1+Re Z+Im Z)/2 and V = (1+Re Z−Im Z)/2. The nth binary digits of U and V are the two entries in the following table. This follows by applying the two real linear functionals term by term and using ∑2⁻ⁿ = 1. Each column contains both digits arbitrarily late for a character of order four, since each value is attained on a reduced residue class containing infinitely many primes. This gives the canonical binary expansions. For the quartic character modulo five the value identifies the residue itself.

| χ(sₙ) | nth bit of U | nth bit of V | residue modulo five when χ(2)=i |
|---|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| i | 1 | 0 | 2 |
| −1 | 0 | 0 | 4 |
| −i | 0 | 1 | 3 |

For example, the primes 2, 3, 7, 11 and 13 give digit pairs 10, 01, 10, 11 and 01. For a character of order three there is also a direct decoder at b = 2. The binary expansion of (1+2 Re(conj(v)Z))/3 indicates exactly the positions with χ(sₙ) = v, for each cube root of unity v. Indeed the real part of conj(v)χ is one on a match and −1/2 otherwise. For higher orders a sufficient condition for decoding at base b is sin(π/m) ≥ 1/(b−1), where m is the order. After multiplying the tail by b, its distance to the first character value is strictly less than 1/(b−1) because the remaining values do not all point in one direction. The distinct mth roots are separated by at least 2 sin(π/m), so the first value is uniquely nearest. Subtract it and repeat. These decoding statements are on paper. The immediate formal target is the two-bit identity for the original quartic character modulo five.

An additional degree bound follows on paper for a genuinely nonreal character with values in either of these two imaginary quadratic fields. Its conjugate character is distinct, and its numerical value is the complex conjugate of Zχ, since the prime weights b⁻ⁿ are real. The principal value and these two values are linearly independent. Hence Zχ is nonreal and its real part is irrational: a rational real part would give a relation between 1, Zχ and its conjugate. A nonreal algebraic number of degree two over ℚ has rational real part by the trace formula. Consequently Zχ lies outside every quadratic field over ℚ, and if it is algebraic its degree is at least three. This includes the original example of the quartic character modulo five.

### Formal Mahler relations for rational weights

For every nonconstant rational weight on the reduced classes, the native prime power series and its iterated substitutions by any fixed radix at least two are linearly independent together with 1 over the rational function field in characteristic zero. The prime enumeration omits precisely the prime divisors of the modulus. The closed theorem is `External.independentNativeWeightDilates` in `research/external/MahlerRationalWeights.lean`. This classifies formal identities for rational weights, including the signed digits of nonprincipal quadratic characters. It leaves the arithmetic of individual evaluations open beyond the numerical results above.

The same independence holds for every nonconstant algebraic weight in a characteristic-zero field K, over K(X). In particular it holds over ℂ(X) for every nonprincipal complex Dirichlet character, including imprimitive characters. The targets are `External.algebraicWeightMahlerLaw` and `External.complexCharacterMahlerLaw` in `research/external/MahlerAlgebraicWeights.lean`. Constant weight c gives the rational function cX/(1−X).

For any prime p dividing the radix, take a prime ideal P above p in the number field generated by the weights. Subtract one fixed weight and let I be the nonzero fractional ideal generated by the differences. Every element of its inverse ideal scales all differences to algebraic integers. Some scaling makes at least one difference survive modulo P, since otherwise the product of I with its inverse would lie in P. The support of the reduced weights has positive limiting density and arbitrarily long zero blocks. These properties exclude automaticity. Finite-field denominator clearing and residue transfer give independence over K(X), and undoing the affine normalization restores the original series.

For a hand check, take the character modulo five with χ(2)=i and radix two. At P=(1−i), all four character values reduce to one. Subtracting 1 and dividing by i−1 gives the weights 0, 1, 1+i, i at the values 1, i, −1, −i respectively. Their residues are 0, 1, 0, 1. This example tests the normalization even at a ramified prime. The result concerns formal functional equations. Transcendence of the original numerical value ρ remains open.
