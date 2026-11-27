/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstant.General.ResidueRuns

/-!
# Prime runs force unbounded discrepancy from every affine trend

Let `q ≥ 1` and let `f` assign a value in a real normed space `E` to each residue modulo `q`,
not constant on the units. If every unit class modulo `q` contains arbitrarily long runs of
consecutive primes (`ShiuHypothesis q`), then the partial sums `∑_{k<n} f(p_k)` stay at bounded
distance from no affine function `a + n • c`, whatever the intercept `a` and the slope `c`.

The argument is a single comparison. If `‖∑_{k<n} f(p_k) - (a + n • c)‖ ≤ C` for all `n`, a run
of `L` consecutive primes in the class `u` changes the partial sum by `L • f(u)` and the trend by
`L • c`, so `L • ‖f(u) - c‖ ≤ 2 C` for every `L`, that is `f(u) = c`. This holds for every unit
`u`, so `f` is constant on the units. No analytic number theory is used beyond the hypothesis.

For a nonprincipal Dirichlet character `χ`, of any order, this shows that the partial sums
`S_χ(n) = ∑_{k<n} χ(p_k)` over all primes `p_0 = 2 < p_1 < ⋯` are not `a + c n + O(1)` for any
complex `a` and `c`; in particular they are unbounded. The same holds for every real projection
`n ↦ ∑_{k<n} re (u · χ(p_k))` that is not constant on the units, which is the case exactly when
`u ≠ 0` and either `χ` is not real or `re u ≠ 0` (`DirichletCharacter.exists_re_mul_apply_ne_iff`):
for `χ ^ 2 ≠ 1` every nonzero projection, including `im S_χ`, has unbounded discrepancy.

## Indexing

Two enumerations of the primes occur. The **all-prime** indexing `p_k = Nat.nth Nat.Prime k`
includes the finitely many primes dividing `q`; at these the weight `f` takes arbitrary values
(for a Dirichlet character, `χ(p) = 0`), and they do not affect the statements, because the
hypothesis only constrains `f` on units and the runs lie in unit classes. The **coprime-prime**
indexing `RokickiConstant.coprimePrimeUnit q k` enumerates the primes coprime to `q`. Both are
covered; `ShiuHypothesis q` supplies runs in each directly.

## Main statements

* `RokickiConstant.eq_of_forall_norm_sum_range_sub_le`: the comparison, for any sequence with
  runs of a value `v` of every length.
* `RokickiConstant.ShiuHypothesis.not_exists_norm_sum_nth_prime_sub_le`: all-prime indexing,
  weights on `ZMod q`.
* `RokickiConstant.ShiuHypothesis.not_exists_norm_sum_coprimePrimeUnit_sub_le`: coprime-prime
  indexing, weights on the units.
* `RokickiConstant.ShiuHypothesis.not_exists_norm_sum_sub_add_mul_le`,
  `RokickiConstant.ShiuHypothesis.not_exists_norm_sum_le`: `S_χ(n) ≠ a + c n + O(1)` and
  `S_χ` unbounded, for every nonprincipal `χ`.
* `RokickiConstant.ShiuHypothesis.not_exists_abs_sum_re_mul_sub_le` and its corollaries for
  `re S_χ`, `im S_χ` and every nonzero projection of a nonreal `χ`.

## References

* D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. (2) 61 (2000), 359–373.

## Tags

consecutive primes, Shiu, Dirichlet character, partial sums, discrepancy
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace RokickiConstant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Runs pin the slope.** If a sequence `x` has runs `x k = ⋯ = x (k + L - 1) = v` of every
length `L`, and its partial sums stay within `C` of the affine function `a + n • c`, then
`v = c`. -/
theorem eq_of_forall_norm_sum_range_sub_le {x : ℕ → E} {v a c : E} {C : ℝ}
    (hv : ∀ L, ∃ k, ∀ i < L, x (k + i) = v)
    (hC : ∀ n, ‖∑ k ∈ range n, x k - (a + (n : ℝ) • c)‖ ≤ C) : v = c := by
  have hL (L : ℕ) : L * ‖v - c‖ ≤ 2 * C := by
    obtain ⟨k, hk⟩ := hv L
    have hsum : ∑ i ∈ range (k + L), x i = ∑ i ∈ range k, x i + (L : ℝ) • v := by
      rw [sum_range_add, sum_congr rfl fun i hi ↦ hk i (mem_range.1 hi), sum_const, card_range,
        Nat.cast_smul_eq_nsmul]
    have hdiff : (L : ℝ) • (v - c) =
        (∑ i ∈ range (k + L), x i - (a + ((k + L : ℕ) : ℝ) • c)) -
          (∑ i ∈ range k, x i - (a + (k : ℝ) • c)) := by
      rw [hsum, Nat.cast_add, add_smul, smul_sub]
      abel
    calc (L : ℝ) * ‖v - c‖ = ‖(L : ℝ) • (v - c)‖ := by rw [norm_smul, Real.norm_natCast]
      _ ≤ C + C := hdiff ▸ (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
      _ = 2 * C := by ring
  by_contra hne
  have hpos : 0 < ‖v - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨L, hL'⟩ := exists_nat_gt (2 * C / ‖v - c‖)
  rw [div_lt_iff₀ hpos] at hL'
  linarith [hL L]

/-- A sequence with runs of every length of two different values has partial sums at unbounded
distance from every affine function `a + n • c`. -/
theorem not_exists_norm_sum_range_sub_le {x : ℕ → E} {v v' : E} (hvv' : v ≠ v')
    (hv : ∀ L, ∃ k, ∀ i < L, x (k + i) = v) (hv' : ∀ L, ∃ k, ∀ i < L, x (k + i) = v') :
    ¬ ∃ a c : E, ∃ C : ℝ, ∀ n, ‖∑ k ∈ range n, x k - (a + (n : ℝ) • c)‖ ≤ C := by
  rintro ⟨a, c, C, hC⟩
  exact hvv' ((eq_of_forall_norm_sum_range_sub_le hv hC).trans
    (eq_of_forall_norm_sum_range_sub_le hv' hC).symm)

namespace ShiuHypothesis

variable {q : ℕ} [NeZero q]

/-- Under Shiu's theorem, every unit class modulo `q` contains runs of every length of
consecutive primes, in the all-prime indexing `p_k = Nat.nth Nat.Prime k`. -/
theorem exists_run_nth_prime (h : ShiuHypothesis q) (u : (ZMod q)ˣ) (L : ℕ) :
    ∃ k, ∀ i < L, ((Nat.nth Nat.Prime (k + i) : ℕ) : ZMod q) = u := by
  obtain ⟨k, hk⟩ := h (u : ZMod q).val (ZMod.val_coe_unit_coprime u) L
  exact ⟨k, fun i hi ↦ by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hk i hi), ZMod.natCast_zmod_val]⟩

/-- **Unbounded discrepancy, all primes.** Under Shiu's theorem, let `f` be a function on
`ZMod q`, with values in a real normed space, not constant on the units. Then
`∑_{k<n} f(p_k)` over the primes `p_0 = 2 < p_1 < ⋯` is not `a + n • c + O(1)` for any `a`
and `c`. The values of `f` at non-units, met at the finitely many primes dividing `q`, are
arbitrary. -/
theorem not_exists_norm_sum_nth_prime_sub_le (h : ShiuHypothesis q) {f : ZMod q → E}
    (hf : ∃ u v : (ZMod q)ˣ, f u ≠ f v) :
    ¬ ∃ a c : E, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, f (Nat.nth Nat.Prime k) - (a + (n : ℝ) • c)‖ ≤ C := by
  obtain ⟨u, v, huv⟩ := hf
  refine not_exists_norm_sum_range_sub_le huv (fun L ↦ ?_) fun L ↦ ?_
  · obtain ⟨k, hk⟩ := h.exists_run_nth_prime u L
    exact ⟨k, fun i hi ↦ congrArg f (hk i hi)⟩
  · obtain ⟨k, hk⟩ := h.exists_run_nth_prime v L
    exact ⟨k, fun i hi ↦ congrArg f (hk i hi)⟩

/-- **Unbounded discrepancy, primes coprime to `q`.** Under Shiu's theorem, for a nonconstant
function `w` on the units modulo `q`, the sums `∑_{k<n} w(r_k)` over the primes
`r_0 < r_1 < ⋯` coprime to `q` are not `a + n • c + O(1)` for any `a` and `c`. -/
theorem not_exists_norm_sum_coprimePrimeUnit_sub_le (h : ShiuHypothesis q)
    {w : (ZMod q)ˣ → E} (hw : ∃ u v, w u ≠ w v) :
    ¬ ∃ a c : E, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, w (coprimePrimeUnit q k) - (a + (n : ℝ) • c)‖ ≤ C := by
  obtain ⟨u, v, huv⟩ := hw
  refine not_exists_norm_sum_range_sub_le huv (fun L ↦ ?_) fun L ↦ ?_
  · obtain ⟨k, hk⟩ := h.exists_run u L
    exact ⟨k, fun i hi ↦ congrArg w (hk i hi)⟩
  · obtain ⟨k, hk⟩ := h.exists_run v L
    exact ⟨k, fun i hi ↦ congrArg w (hk i hi)⟩

/-- Real-valued weights: `∑_{k<n} f(p_k)` is not `a + c n + O(1)` for real `a` and `c`. -/
theorem not_exists_abs_sum_nth_prime_sub_le (h : ShiuHypothesis q) {f : ZMod q → ℝ}
    (hf : ∃ u v : (ZMod q)ˣ, f u ≠ f v) :
    ¬ ∃ a c C : ℝ, ∀ n, |∑ k ∈ range n, f (Nat.nth Nat.Prime k) - (a + c * n)| ≤ C := by
  rintro ⟨a, c, C, hC⟩
  refine h.not_exists_norm_sum_nth_prime_sub_le hf ⟨a, c, C, fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, smul_eq_mul, mul_comm]
  exact hC n

variable {χ : DirichletCharacter ℂ q}

/-- **Every nonprincipal character, every slope.** Under Shiu's theorem, for a nonprincipal
Dirichlet character `χ` of any order, `S_χ(n) = ∑_{k<n} χ(p_k)` is not `a + c n + O(1)` for any
complex `a` and `c`. -/
theorem not_exists_norm_sum_sub_add_mul_le (h : ShiuHypothesis q) (hχ : χ ≠ 1) :
    ¬ ∃ a c : ℂ, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, χ (Nat.nth Nat.Prime k) - (a + c * n)‖ ≤ C := by
  rintro ⟨a, c, C, hC⟩
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.1 hχ
  refine h.not_exists_norm_sum_nth_prime_sub_le (f := fun x ↦ χ x)
    ⟨u, 1, by simpa using hu⟩ ⟨a, c, C, fun n ↦ ?_⟩
  rw [Complex.real_smul, Complex.ofReal_natCast, mul_comm]
  exact hC n

/-- **Unbounded character sums in every order.** Under Shiu's theorem, the partial sums
`S_χ(n) = ∑_{k<n} χ(p_k)` of a nonprincipal Dirichlet character are unbounded. -/
theorem not_exists_norm_sum_le (h : ShiuHypothesis q) (hχ : χ ≠ 1) :
    ¬ ∃ C : ℝ, ∀ n, ‖∑ k ∈ range n, χ (Nat.nth Nat.Prime k)‖ ≤ C := by
  rintro ⟨C, hC⟩
  exact h.not_exists_norm_sum_sub_add_mul_le hχ ⟨0, 0, C, fun n ↦ by simpa using hC n⟩

/-- **Real projections.** Under Shiu's theorem, if `re (u · χ)` is not constant on the units,
then `∑_{k<n} re (u · χ(p_k))` is not `a + c n + O(1)` for any real `a` and `c`. -/
theorem not_exists_abs_sum_re_mul_sub_le (h : ShiuHypothesis q) {u : ℂ}
    (hu : ∃ s t : (ZMod q)ˣ, (u * χ s).re ≠ (u * χ t).re) :
    ¬ ∃ a c C : ℝ,
      ∀ n, |∑ k ∈ range n, (u * χ (Nat.nth Nat.Prime k)).re - (a + c * n)| ≤ C :=
  h.not_exists_abs_sum_nth_prime_sub_le (f := fun x ↦ (u * χ x).re) hu

end ShiuHypothesis

end RokickiConstant

namespace DirichletCharacter

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

/-- A projection `re (u · χ)` of a nonprincipal character is constant on the units exactly
when `u = 0`, or `χ` is real and `re u = 0`. -/
theorem exists_re_mul_apply_ne_iff (hχ : χ ≠ 1) {u : ℂ} :
    (∃ s t : (ZMod q)ˣ, (u * χ s).re ≠ (u * χ t).re) ↔ u ≠ 0 ∧ (χ ^ 2 ≠ 1 ∨ u.re ≠ 0) := by
  constructor
  · rintro ⟨s, t, hst⟩
    refine ⟨by rintro rfl; simp at hst, not_and_or.1 fun ⟨h2, hu⟩ ↦ hst ?_⟩
    have hre (s : (ZMod q)ˣ) : (u * χ s).re = 0 := by
      have hs : χ s ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, h2, MulChar.one_apply_coe]
      rcases sq_eq_one_iff.1 hs with hs | hs <;> simp [hs, hu]
    rw [hre, hre]
  · rintro ⟨hu0, hχu⟩
    by_contra H
    simp only [not_exists, not_not] at H
    have h1 (s : (ZMod q)ˣ) : (u * χ s).re = u.re := by simpa using H s 1
    by_cases h2 : χ ^ 2 = 1
    · obtain ⟨s, hs⟩ := MulChar.ne_one_iff.1 hχ
      have hs2 : χ s ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, h2, MulChar.one_apply_coe]
      have hs' : χ s = -1 := (sq_eq_one_iff.1 hs2).resolve_left hs
      have := h1 s
      rw [hs', mul_neg_one, Complex.neg_re] at this
      exact (hχu.resolve_left (not_not.2 h2)) (by linarith)
    · obtain ⟨s, hs⟩ := MulChar.ne_one_iff.1 h2
      rw [MulChar.pow_apply_coe] at hs
      set z := χ s with hz
      have hnorm : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, unit_norm_eq_one, one_pow]
      have hinv : χ (s⁻¹ : (ZMod q)ˣ) = (starRingEnd ℂ) z := by
        rw [map_units_inv, ← hz, Complex.inv_eq_conj (by rw [hz, unit_norm_eq_one])]
      have ha := h1 s
      have hb := h1 s⁻¹
      rw [hinv] at hb
      change (u * z).re = u.re at ha
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at ha hb
      have him : z.im ≠ 0 := by
        intro him
        refine hs (Complex.ext ?_ ?_)
        · simp [pow_two, him]
          nlinarith
        · simp [pow_two, him]
      have huim : u.im = 0 := by
        have : u.im * z.im = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right him
      have hre1 : z.re ≠ 1 := fun h ↦ him (by nlinarith)
      have hure : u.re = 0 := by
        have : u.re * (z.re - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hre1)
      exact hu0 (Complex.ext hure huim)

end DirichletCharacter

namespace RokickiConstant.ShiuHypothesis

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Under Shiu's theorem, `re S_χ(n) = ∑_{k<n} re χ(p_k)` is not `a + c n + O(1)` for a
nonprincipal `χ`; in particular it is unbounded. -/
theorem not_exists_abs_sum_re_sub_le (h : ShiuHypothesis q) (hχ : χ ≠ 1) :
    ¬ ∃ a c C : ℝ, ∀ n, |∑ k ∈ range n, (χ (Nat.nth Nat.Prime k)).re - (a + c * n)| ≤ C := by
  simpa using h.not_exists_abs_sum_re_mul_sub_le (u := 1)
    ((DirichletCharacter.exists_re_mul_apply_ne_iff hχ).2 ⟨one_ne_zero, .inr (by simp)⟩)

/-- Under Shiu's theorem, for a nonreal character (`χ ^ 2 ≠ 1`) every nonzero real projection
`∑_{k<n} re (u · χ(p_k))` is not `a + c n + O(1)`. -/
theorem not_exists_abs_sum_re_mul_sub_le_of_sq_ne_one (h : ShiuHypothesis q) (hχ : χ ^ 2 ≠ 1)
    {u : ℂ} (hu : u ≠ 0) :
    ¬ ∃ a c C : ℝ,
      ∀ n, |∑ k ∈ range n, (u * χ (Nat.nth Nat.Prime k)).re - (a + c * n)| ≤ C :=
  h.not_exists_abs_sum_re_mul_sub_le <|
    (DirichletCharacter.exists_re_mul_apply_ne_iff fun h1 ↦ hχ (by rw [h1, one_pow])).2
      ⟨hu, .inl hχ⟩

/-- Under Shiu's theorem, for a nonreal character (`χ ^ 2 ≠ 1`),
`im S_χ(n) = ∑_{k<n} im χ(p_k)` is not `a + c n + O(1)`; in particular it is unbounded. -/
theorem not_exists_abs_sum_im_sub_le (h : ShiuHypothesis q) (hχ : χ ^ 2 ≠ 1) :
    ¬ ∃ a c C : ℝ, ∀ n, |∑ k ∈ range n, (χ (Nat.nth Nat.Prime k)).im - (a + c * n)| ≤ C := by
  simpa using h.not_exists_abs_sum_re_mul_sub_le_of_sq_ne_one hχ (u := -Complex.I) (by simp)

end RokickiConstant.ShiuHypothesis
