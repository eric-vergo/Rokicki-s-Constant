/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import RokickiConstant.General.Diophantine
import RokickiConstant.General.ErrorDistribution

/-!
# The exponential rate of the truncation errors of a binary expansion

Let `d` be a sequence of binary digits with value `x`, and let
`Eₙ = x - ∑_{k < n} d k / 2 ^ (k + 1) = Tₙ / 2 ^ n` be the error of the truncation after `n`
digits, where `Tₙ = binaryTail d n ∈ [0, 1]`. Trivially `Eₙ ≤ 2 ^ (-n)`. Conversely, if the
digit `1` has a positive density, the gap from position `n` to the next digit `1` is `o(n)`, so
`Tₙ ≥ 2 ^ (-o(n))` and the `n`-th root of `Eₙ` tends to `1 / 2`.

For Rokicki's constant the truncations are the binary prefixes `A362583 (n + 1) / 2 ^ n`, so a
prefix with `n` binary digits approximates `ρ` to exactly `n + o(n)` binary digits: for every
`ε > 0`, eventually `2 ^ (-(1 + ε) n) < ρ - A362583 (n + 1) / 2 ^ n < 2 ^ (-n)`.

## Main statements

* `tendsto_binaryTail_rpow_inv`, `tendsto_binaryTail_div_two_pow_rpow_inv`: if the digit `1` has
  positive density, `Tₙ ^ (1 / n) → 1` and `Eₙ ^ (1 / n) → 1 / 2`.
* `Real.rokickiConstant_sub_oeisA362583_div_two_pow`: the error of the binary prefix of `ρ` is
  `binaryTail rokickiDigit n / 2 ^ n`, and it lies strictly between `0` and `2 ^ (-n)`.
* `Real.tendsto_rokickiConstant_sub_oeisA362583_div_two_pow_rpow_inv`,
  `Real.tendsto_logb_rokickiConstant_sub_oeisA362583_div_two_pow_div`,
  `Real.eventually_one_div_two_rpow_lt_rokickiConstant_sub_oeisA362583_div_two_pow`: if the odd
  primes `3` modulo `4` have a positive density among the odd primes, the `n`-th root of the
  prefix error tends to `1 / 2`, its base-`2` logarithm is `-n + o(n)`, and it exceeds
  `2 ^ (-(1 + ε) n)` for large `n`.

## Tags

binary expansion, truncation error, dyadic approximation
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset

section Rate

variable {d : ℕ → ℕ}

/-- If the digit `1` has positive density, it occurs after every position. -/
theorem exists_eq_one_of_tendsto_sum_div (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) (hpos : 0 < δ)
    (n : ℕ) : ∃ k, d (n + k) = 1 := by
  by_contra hne
  push Not at hne
  have hle (m : ℕ) : ∑ k ∈ range m, (d k : ℝ) ≤ n := by
    calc ∑ k ∈ range m, (d k : ℝ) ≤ ∑ k ∈ range m, if k < n then (1 : ℝ) else 0 := by
          refine sum_le_sum fun k _ ↦ ?_
          split_ifs with hk
          · exact_mod_cast hd k
          · have := hne (k - n)
            rw [show n + (k - n) = k by omega] at this
            have := hd k
            have : d k = 0 := by omega
            simp [this]
      _ = ((range m).filter (· < n)).card := by rw [sum_ite, sum_const_zero, sum_const]; simp
      _ ≤ n := by
          exact_mod_cast (card_le_card fun k hk ↦ mem_range.mpr (mem_filter.mp hk).2).trans
            (card_range n).le
  have h0 : Tendsto (fun m : ℕ ↦ (n : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have : δ ≤ 0 := le_of_tendsto_of_tendsto' hδ h0 fun m ↦
    div_le_div_of_nonneg_right (hle m) (Nat.cast_nonneg m)
  linarith

/-- If the digit `1` occurs after position `n`, the tail `Tₙ` is positive. -/
theorem binaryTail_pos_of_exists (hd : ∀ k, d k ≤ 1) {n : ℕ} (h : ∃ k, d (n + k) = 1) :
    0 < binaryTail d n := by
  refine (binaryTail_mem_Icc hd n).1.lt_of_ne' fun h0 ↦ ?_
  obtain ⟨k, hk⟩ := h
  rw [(binaryTail_eq_zero_iff hd).mp h0 k] at hk
  exact zero_ne_one hk

/-- **Rate of the normalized errors.** If the digit `1` has positive density, the `n`-th root of
the normalized error `Tₙ` tends to `1`. -/
theorem tendsto_binaryTail_rpow_inv (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) (hpos : 0 < δ) :
    Tendsto (fun N : ℕ ↦ binaryTail d N ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
  classical
  have hex := exists_eq_one_of_tendsto_sum_div hd hδ hpos
  set g : ℕ → ℕ := fun N ↦ Nat.find (hex N)
  have hg (N : ℕ) : d (N + g N) = 1 := Nat.find_spec (hex N)
  set S : ℕ → ℝ := fun n ↦ ∑ k ∈ range n, (d k : ℝ)
  -- No digit `1` lies strictly between `N` and `N + g N`, so the digit sums agree there.
  have hS (N : ℕ) : S (N + g N) = S N := by
    simp only [S]
    rw [sum_range_add, add_eq_left]
    refine sum_eq_zero fun i hi ↦ ?_
    have hlt := Nat.find_min (hex N) (mem_range.mp hi)
    have := hd (N + i)
    have : d (N + i) = 0 := by omega
    simp [this]
  have hb : Tendsto (fun N : ℕ ↦ S (N + g N) / (N + g N : ℕ)) atTop (𝓝 δ) :=
    hδ.comp (tendsto_atTop_mono (fun N ↦ Nat.le_add_right N (g N)) tendsto_id)
  -- Hence `(N + g N) / N → 1`, that is `g N / N → 0`.
  have hratio : Tendsto (fun N : ℕ ↦ (S N / N) / (S (N + g N) / (N + g N : ℕ))) atTop
      (𝓝 (δ / δ)) := hδ.div hb hpos.ne'
  rw [div_self hpos.ne'] at hratio
  have hgN : Tendsto (fun N : ℕ ↦ ((g N + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (hratio.sub_const 1).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_self, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hδ.eventually (lt_mem_nhds hpos)] with N hN hSN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have hSN' : S N ≠ 0 := fun h0 ↦ by
      simp only [S] at h0
      simp [h0] at hSN
    simp only [Function.comp, hS]
    push_cast
    field_simp
    ring
  -- Lower bound `Tₙ ^ (1 / N) ≥ (1 / 2) ^ ((g N + 1) / N) → 1`, upper bound `1`.
  have hlow : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (((g N + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹)) atTop
      (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 / 2 : ℝ)).rpow hgN (Or.inl (by norm_num))
    rwa [Real.rpow_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N ↦ ?_)
    (fun N ↦ Real.rpow_le_one (binaryTail_mem_Icc hd N).1 (binaryTail_mem_Icc hd N).2
      (by positivity))
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, div_pow, one_pow]
  exact Real.rpow_le_rpow (by positivity) (one_div_two_pow_le_binaryTail hd (hg N)) (by positivity)

/-- **Rate of the truncation errors.** If the digit `1` has positive density, the `n`-th root of
the truncation error `Tₙ / 2 ^ n` tends to `1 / 2`. -/
theorem tendsto_binaryTail_div_two_pow_rpow_inv (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) (hpos : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (binaryTail d N / 2 ^ N) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  refine ((tendsto_binaryTail_rpow_inv hd hδ hpos).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.div_rpow (binaryTail_mem_Icc hd N).1 (by positivity),
    Real.pow_rpow_inv_natCast (by norm_num) (by omega)]

/-- **Number of correct binary digits.** If the digit `1` has positive density, the truncation
error after `n` digits is `2 ^ (-n + o(n))`. -/
theorem tendsto_logb_binaryTail_div_two_pow_div (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) (hpos : 0 < δ) :
    Tendsto (fun N : ℕ ↦ Real.logb 2 (binaryTail d N / 2 ^ N) / N) atTop (𝓝 (-1)) := by
  have h := ((tendsto_binaryTail_div_two_pow_rpow_inv hd hδ hpos).log (by norm_num)).div_const
    (Real.log 2)
  rw [one_div, Real.log_inv, neg_div, div_self (Real.log_pos one_lt_two).ne'] at h
  refine h.congr fun N ↦ ?_
  have hT := binaryTail_pos_of_exists hd (exists_eq_one_of_tendsto_sum_div hd hδ hpos N)
  rw [Real.log_rpow (div_pos hT (by positivity)), Real.logb]
  ring

/-- **Lower bound for the truncation errors.** If the digit `1` has positive density, then for
every `ε > 0` the truncation error after `n` digits exceeds `(1 / 2) ^ ((1 + ε) n)` for all large
`n`. -/
theorem eventually_one_div_two_rpow_lt_binaryTail_div_two_pow (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) (hpos : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ ((1 + ε) * N) < binaryTail d N / 2 ^ N := by
  have hlt : (1 / 2 : ℝ) ^ (1 + ε) < 1 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : (1 : ℝ) < 1 + ε)
  filter_upwards [(tendsto_binaryTail_div_two_pow_rpow_inv hd hδ hpos).eventually
    (lt_mem_nhds hlt), eventually_ge_atTop 1] with N hN hN1
  have hE : 0 ≤ binaryTail d N / 2 ^ N := div_nonneg (binaryTail_mem_Icc hd N).1 (by positivity)
  have := pow_lt_pow_left₀ hN (by positivity) (n := N) (by omega)
  rwa [← Real.rpow_mul_natCast (by norm_num), Real.rpow_inv_natCast_pow hE (by omega)] at this

end Rate

section Rokicki

open RokickiConstant Real

namespace Real

/-- The scaled error of the binary prefix of `ρ` with `n` digits is the normalized error:
`2 ^ n (ρ - A362583 (n + 1) / 2 ^ n) = binaryTail rokickiDigit n`. -/
theorem two_pow_mul_rokickiConstant_sub_oeisA362583_div_two_pow (n : ℕ) :
    2 ^ n * (rokickiConstant - oeisA362583 n / 2 ^ n) = binaryTail rokickiDigit n := by
  have h := two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one n
  rw [← rokickiConstant] at h
  have hA : (oeisA362583 n : ℝ) = ∑ k ∈ range n, (rokickiDigit k : ℝ) * 2 ^ (n - 1 - k) := by
    simp [oeisA362583]
  rw [mul_sub, mul_div_cancel₀ _ (by positivity), hA, ← h]
  ring

/-- The error of the binary prefix of `ρ` with `n` digits is `binaryTail rokickiDigit n / 2 ^ n`. -/
theorem rokickiConstant_sub_oeisA362583_div_two_pow (n : ℕ) :
    rokickiConstant - oeisA362583 n / 2 ^ n = binaryTail rokickiDigit n / 2 ^ n := by
  rw [← two_pow_mul_rokickiConstant_sub_oeisA362583_div_two_pow, mul_div_cancel_left₀ _
    (by positivity)]

/-- The binary prefix of `ρ` with `n` digits is a strict lower approximation with error below
`2 ^ (-n)`. -/
theorem rokickiConstant_sub_oeisA362583_div_two_pow_mem_Ioo (n : ℕ) :
    rokickiConstant - oeisA362583 n / 2 ^ n ∈ Set.Ioo 0 (1 / 2 ^ n) := by
  rw [rokickiConstant_sub_oeisA362583_div_two_pow]
  exact ⟨div_pos (binaryTail_rokickiDigit_pos n) (by positivity),
    div_lt_div_of_pos_right (binaryTail_rokickiDigit_lt_one n) (by positivity)⟩

/-- **Rate of the prefix errors of `ρ`.** If the odd primes `3` modulo `4` have positive density
among the odd primes, the `n`-th root of `ρ - A362583 (n + 1) / 2 ^ n` tends to `1 / 2`. -/
theorem tendsto_rokickiConstant_sub_oeisA362583_div_two_pow_rpow_inv {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiDigit k : ℝ)) / n) atTop (𝓝 δ))
    (hpos : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (rokickiConstant - oeisA362583 N / 2 ^ N) ^ ((N : ℝ)⁻¹)) atTop
      (𝓝 (1 / 2)) := by
  simp only [rokickiConstant_sub_oeisA362583_div_two_pow]
  exact tendsto_binaryTail_div_two_pow_rpow_inv rokickiDigit_le_one hδ hpos

/-- **Correct binary digits of the prefixes of `ρ`.** If the odd primes `3` modulo `4` have
positive density among the odd primes, the binary prefix of `ρ` with `n` digits has error
`2 ^ (-n + o(n))`. -/
theorem tendsto_logb_rokickiConstant_sub_oeisA362583_div_two_pow_div {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiDigit k : ℝ)) / n) atTop (𝓝 δ))
    (hpos : 0 < δ) :
    Tendsto (fun N : ℕ ↦ logb 2 (rokickiConstant - oeisA362583 N / 2 ^ N) / N) atTop
      (𝓝 (-1)) := by
  simp only [rokickiConstant_sub_oeisA362583_div_two_pow]
  exact tendsto_logb_binaryTail_div_two_pow_div rokickiDigit_le_one hδ hpos

/-- **Two-sided bounds for the prefix errors of `ρ`.** If the odd primes `3` modulo `4` have
positive density among the odd primes, then for every `ε > 0` and all large `n`,
`(1 / 2) ^ ((1 + ε) n) < ρ - A362583 (n + 1) / 2 ^ n < (1 / 2) ^ n`. -/
theorem eventually_one_div_two_rpow_lt_rokickiConstant_sub_oeisA362583_div_two_pow {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiDigit k : ℝ)) / n) atTop (𝓝 δ))
    (hpos : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ ((1 + ε) * N) < rokickiConstant - oeisA362583 N / 2 ^ N ∧
      rokickiConstant - oeisA362583 N / 2 ^ N < (1 / 2) ^ N := by
  filter_upwards [eventually_one_div_two_rpow_lt_binaryTail_div_two_pow rokickiDigit_le_one hδ
    hpos hε] with N hN
  rw [rokickiConstant_sub_oeisA362583_div_two_pow, one_div_pow]
  have h := (rokickiConstant_sub_oeisA362583_div_two_pow_mem_Ioo N).2
  rw [rokickiConstant_sub_oeisA362583_div_two_pow] at h
  exact ⟨hN, h⟩

end Real

end Rokicki
