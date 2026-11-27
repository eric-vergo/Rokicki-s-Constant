/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP
import RokickiConstant.General.Normal

/-!
# The distribution of the normalized truncation errors of a binary expansion

Let `d` be a sequence of binary digits with value `x = ∑ₖ d k / 2 ^ (k + 1)`. Truncating the
expansion after `n` digits leaves the error `x - ∑_{k < n} d k / 2 ^ (k + 1) = Tₙ / 2 ^ n`, where
`Tₙ = binaryTail d n ∈ [0, 1]` is the *normalized error*. When no tail of `d` consists of ones only,
`Tₙ` is the fractional part of `2 ^ n x`. For Rokicki's constant `ρ`, the normalized errors are the
tails `binaryTail rokickiDigit n`.

This file studies the statistics of the sequence `Tₙ`:

* its Cesàro mean equals the density of the digit `1`;
* its upper and lower limits are `1` and `0` as soon as the digits contain arbitrarily long runs of
  ones, respectively of zeros;
* it is uniformly distributed in `[0, 1]` if and only if `d` is normal in base `2`.

For `ρ`, the last statement gives: the fractional parts of `2 ^ n ρ` are uniformly distributed
modulo `1` if and only if `ρ` is normal in base `2`, if and only if the residue words modulo `4` of
consecutive primes are equidistributed.

## Main definitions

* `IsUniformlyDistributedModOne u`: the fractional parts of `u n` are uniformly distributed in
  `[0, 1]`, in the sense of Weyl.
* `ConsecutivePrimesRuns q a`: for every `L` there are infinitely many runs of `L` consecutive
  primes that are all `a` modulo `q`. Shiu (2000) proved this for every `a` coprime to `q`.

## Main statements

* `tendsto_sum_binaryTail_div`: if the digit `1` has density `δ`, the mean of the first `N`
  normalized errors tends to `δ`.
* `limsup_binaryTail_eq_one`, `liminf_binaryTail_eq_zero`: arbitrarily long runs of ones (of
  zeros) force upper limit `1` (lower limit `0`).
* `isUniformlyDistributedModOne_binaryTail_iff` and
  `isUniformlyDistributedModOne_two_pow_mul_tsum_iff`: for digits that are not eventually `1`,
  the normalized errors (equivalently, the numbers `2 ^ n x` modulo `1`) are uniformly distributed
  if and only if the digit sequence is normal in base `2`.
* `fract_two_pow_mul_tsum_eq_binaryTail`, `Real.binaryTail_rokickiDigit_lt_one`: the normalized
  errors of `ρ` are the fractional parts of `2 ^ n ρ`.
* `Real.tendsto_sum_binaryTail_rokickiDigit_div`, `Real.limsup_binaryTail_rokickiDigit_eq_one`,
  `Real.liminf_binaryTail_rokickiDigit_eq_zero`: mean `1 / 2` given density `1 / 2` of the primes
  `3` modulo `4`, upper limit `1` and lower limit `0` given Shiu's runs of congruent primes.
* `Real.isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff_isNormal`,
  `Real.isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed` and
  `Real.isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff`: for Rokicki's constant,
  uniform distribution of `2 ^ n ρ` modulo `1`, normality of `ρ` in base `2` and equidistribution
  of the residue words modulo `4` of consecutive primes are equivalent.

## References

* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. 77 (1916).
* D. D. Wall, *Normal numbers*, PhD thesis, University of California, Berkeley (1949).
* D. K. L. Shiu, *Strings of congruent primes*, J. London Math. Soc. 61 (2000).

## Tags

binary expansion, truncation error, normal number, uniform distribution modulo one
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset

section Prefix

variable {d : ℕ → ℕ}

/-- The tails of a shifted digit sequence are tails of the original one. -/
theorem binaryTail_add_left (d : ℕ → ℕ) (n m : ℕ) :
    binaryTail (fun k ↦ d (n + k)) m = binaryTail d (n + m) := by
  simp only [binaryTail, add_assoc]

/-- Scaling a tail by `2 ^ L` splits off the next `L` digits:
`2 ^ L Tₙ = ∑_{i < L} d (n + i) 2 ^ (L - 1 - i) + Tₙ₊L`. -/
theorem two_pow_mul_binaryTail (hd : ∀ k, d k ≤ 1) (n L : ℕ) :
    2 ^ L * binaryTail d n =
      ((∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) : ℕ) : ℝ) + binaryTail d (n + L) := by
  have h := two_pow_mul_tsum_sub_binaryTail (d := fun k ↦ d (n + k)) (fun k ↦ hd _) L
  rw [← binaryTail_zero, binaryTail_add_left, binaryTail_add_left, add_zero] at h
  push_cast
  linarith

/-- The word of the `L` digits following position `n`, read backwards, as a word over `Fin 2`.
It is the little-endian binary representation of the integer part of `2 ^ L Tₙ`. -/
private def revWord (d : ℕ → ℕ) (n L : ℕ) : Fin L → Fin 2 := fun i ↦ ⟨d (n + i.rev) % 2,
  Nat.mod_lt _ two_pos⟩

private theorem finFunctionFinEquiv_revWord (hd : ∀ k, d k ≤ 1) (n L : ℕ) :
    (finFunctionFinEquiv (revWord d n L) : ℕ) = ∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) := by
  rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦ d (n + i) * 2 ^ (L - 1 - i)),
    ← Equiv.sum_comp Fin.revPerm]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  simp only [revWord, Fin.revPerm_apply, Fin.rev_rev, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd _)),
    Fin.val_rev]
  congr 2
  omega

/-- The integer part of `2 ^ L Tₙ` equals `finFunctionFinEquiv f` exactly when the digits after
position `n` spell the word `f`, read backwards. -/
private theorem sum_eq_finFunctionFinEquiv_iff (hd : ∀ k, d k ≤ 1) (n L : ℕ) (f : Fin L → Fin 2) :
    ∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) = finFunctionFinEquiv f ↔
      ∀ i : Fin L, d (n + i) = f i.rev := by
  rw [← finFunctionFinEquiv_revWord hd, Fin.val_inj, finFunctionFinEquiv.apply_eq_iff_eq,
    funext_iff, ← Fin.revPerm.forall_congr_right]
  refine forall_congr' fun i ↦ ?_
  simp only [revWord, Fin.revPerm_apply, Fin.rev_rev, Fin.ext_iff,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd _))]

/-- If the tail after `n + L` is not `1`, the tail `Tₙ` lies below `m / 2 ^ L` exactly when the
integer with binary digits `d n, …, d (n + L - 1)` is below `m`. -/
theorem binaryTail_lt_div_two_pow_iff (hd : ∀ k, d k ≤ 1) {n L : ℕ}
    (h : binaryTail d (n + L) < 1) (m : ℕ) :
    binaryTail d n < m / 2 ^ L ↔ ∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) < m := by
  have e := two_pow_mul_binaryTail hd n L
  have h0 := (binaryTail_mem_Icc hd (n + L)).1
  rw [lt_div_iff₀ (by positivity), mul_comm, e]
  constructor
  · intro hlt
    exact_mod_cast (show ((∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) : ℕ) : ℝ) < m by linarith)
  · intro hlt
    have : ((∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    linarith

/-- The truncation error after `n` digits is the `n`-th tail scaled by `2 ^ (-n)`. -/
theorem tsum_sub_sum_eq_binaryTail_div (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    ∑' k, (d k : ℝ) / 2 ^ (k + 1) - ∑ k ∈ range n, (d k : ℝ) / 2 ^ (k + 1) =
      binaryTail d n / 2 ^ n := by
  have h := two_pow_mul_tsum_sub_binaryTail hd n
  have hS : ∑ k ∈ range n, (d k : ℝ) / 2 ^ (k + 1) * 2 ^ n =
      ∑ k ∈ range n, (d k : ℝ) * 2 ^ (n - 1 - k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [div_mul_eq_mul_div, mul_div_assoc, show n = n - 1 - k + (k + 1) by omega, pow_add,
      mul_div_cancel_right₀ _ (by positivity),
      show n - 1 - k + (k + 1) - 1 - k = n - 1 - k by omega]
  rw [← sum_mul] at hS
  rw [eq_div_iff (by positivity), sub_mul, hS, mul_comm, ← h]
  ring

/-- If the tail after `n` is not `1`, it is the fractional part of `2 ^ n x`, where `x` is the
value of the expansion. -/
theorem fract_two_pow_mul_tsum_eq_binaryTail (hd : ∀ k, d k ≤ 1) {n : ℕ}
    (h : binaryTail d n < 1) :
    Int.fract (2 ^ n * ∑' k, (d k : ℝ) / 2 ^ (k + 1)) = binaryTail d n := by
  rw [Int.fract_eq_iff]
  refine ⟨(binaryTail_mem_Icc hd n).1, h, ∑ k ∈ range n, (d k : ℤ) * 2 ^ (n - 1 - k), ?_⟩
  rw [two_pow_mul_tsum_sub_binaryTail hd n]
  push_cast
  rfl

end Prefix

section Mean

variable {d : ℕ → ℕ}

/-- The digit `1` has density `δ` from every starting point on: the mean of `d k, …, d (k + N - 1)`
tends to `δ`. -/
private theorem tendsto_sum_add_div {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (d i : ℝ)) / n) atTop (𝓝 δ)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, (d (n + k) : ℝ)) / N) atTop (𝓝 δ) := by
  have h1 : Tendsto (fun N : ℕ ↦ (∑ i ∈ range (N + k), (d i : ℝ)) / (N + k : ℕ) *
      (((N : ℝ) + k) / N)) atTop (𝓝 (δ * 1)) := by
    refine (hδ.comp (tendsto_add_atTop_nat k)).mul ?_
    have : Tendsto (fun N : ℕ ↦ 1 + (k : ℝ) / N) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 := h1.sub (tendsto_const_div_atTop_nhds_zero_nat (∑ i ∈ range k, (d i : ℝ)))
  rw [mul_one, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hNk : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
  rw [add_comm N k, sum_range_add]
  push_cast
  rw [add_comm (k : ℝ)]
  field_simp
  simp only [add_comm k]
  ring

/-- **Mean of the normalized errors.** If the digit `1` has density `δ`, the mean of the first
`N` normalized errors `binaryTail d 0, …, binaryTail d (N - 1)` tends to `δ`. -/
theorem tendsto_sum_binaryTail_div (hd : ∀ k, d k ≤ 1) {δ : ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 δ)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, binaryTail d n) / N) atTop (𝓝 δ) := by
  have key : ∀ N : ℕ, (∑ n ∈ range N, binaryTail d n) / N =
      ∑' k, (∑ n ∈ range N, (d (n + k) : ℝ)) / N * (1 / 2 / 2 ^ k) := by
    intro N
    simp only [binaryTail]
    rw [← Summable.tsum_finsetSum fun n _ ↦ summable_binaryTail hd n, ← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    rw [← sum_div, pow_succ']
    ring
  have hlim : δ = ∑' k : ℕ, δ * (1 / 2 / 2 ^ k) := by
    rw [tsum_mul_left, tsum_geometric_two' 1, mul_one]
  simp only [key]
  rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (hasSum_geometric_two' 1).summable
    (fun k ↦ (tendsto_sum_add_div hδ k).mul_const _) (Eventually.of_forall fun N k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
  calc ∑ n ∈ range N, (d (n + k) : ℝ) ≤ ∑ _n ∈ range N, (1 : ℝ) :=
        sum_le_sum fun n _ ↦ by exact_mod_cast hd (n + k)
    _ = N := by simp

end Mean

section Limits

variable {d : ℕ → ℕ}

/-- A run of `L` ones after position `n` forces `Tₙ ≥ 1 - 2 ^ (-L)`. -/
theorem one_sub_one_div_two_pow_le_binaryTail (hd : ∀ k, d k ≤ 1) {n L : ℕ}
    (h : ∀ i < L, d (n + i) = 1) : 1 - 1 / 2 ^ L ≤ binaryTail d n := by
  have e := two_pow_mul_binaryTail hd n L
  have hsum : ∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i) = 2 ^ L - 1 := by
    rw [sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi), one_mul]]
    clear h e
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero]
      rw [sum_congr rfl fun i _ ↦ by rw [show L - (i + 1) = L - 1 - i by omega]]
      rw [ih, pow_succ]
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      omega
  rw [hsum, Nat.cast_sub Nat.one_le_two_pow] at e
  push_cast at e
  have h0 := (binaryTail_mem_Icc hd (n + L)).1
  rw [sub_le_comm, le_div_iff₀ (by positivity), sub_mul, one_mul]
  rw [mul_comm] at e
  linarith

/-- A run of `L` zeros after position `n` forces `Tₙ ≤ 2 ^ (-L)`. -/
theorem binaryTail_le_one_div_two_pow (hd : ∀ k, d k ≤ 1) {n L : ℕ}
    (h : ∀ i < L, d (n + i) = 0) : binaryTail d n ≤ 1 / 2 ^ L := by
  have e := two_pow_mul_binaryTail hd n L
  rw [sum_eq_zero fun i hi ↦ by rw [h i (mem_range.mp hi), zero_mul], Nat.cast_zero,
    zero_add] at e
  rw [le_div_iff₀ (by positivity), mul_comm, e]
  exact (binaryTail_mem_Icc hd (n + L)).2

/-- Arbitrarily long runs of a digit occur infinitely often: a run of length `N + L` starting at
`m` contains a run of length `L` starting at `m + N ≥ N`. -/
theorem frequently_forall_lt_of_forall_exists {P : ℕ → Prop}
    (h : ∀ L, ∃ m, ∀ i < L, P (m + i)) (L : ℕ) : ∃ᶠ m in atTop, ∀ i < L, P (m + i) := by
  refine frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨m, hm⟩ := h (N + L)
  exact ⟨m + N, by omega, fun i hi ↦ by simpa only [add_assoc] using hm (N + i) (by omega)⟩

/-- **Upper limit of the normalized errors.** If the digits contain arbitrarily long runs of
ones, the normalized errors have upper limit `1`. -/
theorem limsup_binaryTail_eq_one (hd : ∀ k, d k ≤ 1) (h : ∀ L, ∃ n, ∀ i < L, d (n + i) = 1) :
    limsup (binaryTail d) atTop = 1 := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (binaryTail d) :=
    isBoundedUnder_of ⟨1, fun n ↦ (binaryTail_mem_Icc hd n).2⟩
  refine le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦
    (binaryTail_mem_Icc hd n).1) (Eventually.of_forall fun n ↦ (binaryTail_mem_Icc hd n).2)) ?_
  have hL (L : ℕ) : 1 - 1 / 2 ^ L ≤ limsup (binaryTail d) atTop :=
    le_limsup_of_frequently_le
      ((frequently_forall_lt_of_forall_exists (P := fun k ↦ d k = 1) h L).mono fun n hn ↦
      one_sub_one_div_two_pow_le_binaryTail hd hn) hbdd
  have hlim : Tendsto (fun L : ℕ ↦ 1 - 1 / (2 : ℝ) ^ L) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  rw [sub_zero] at hlim
  exact le_of_tendsto' hlim hL

/-- **Lower limit of the normalized errors.** If the digits contain arbitrarily long runs of
zeros, the normalized errors have lower limit `0`. -/
theorem liminf_binaryTail_eq_zero (hd : ∀ k, d k ≤ 1) (h : ∀ L, ∃ n, ∀ i < L, d (n + i) = 0) :
    liminf (binaryTail d) atTop = 0 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (binaryTail d) :=
    isBoundedUnder_of ⟨0, fun n ↦ (binaryTail_mem_Icc hd n).1⟩
  refine le_antisymm ?_ (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦
    (binaryTail_mem_Icc hd n).2) (Eventually.of_forall fun n ↦ (binaryTail_mem_Icc hd n).1))
  have hL (L : ℕ) : liminf (binaryTail d) atTop ≤ 1 / 2 ^ L :=
    liminf_le_of_frequently_le
      ((frequently_forall_lt_of_forall_exists (P := fun k ↦ d k = 0) h L).mono fun n hn ↦
      binaryTail_le_one_div_two_pow hd hn) hbdd
  have hlim : Tendsto (fun L : ℕ ↦ 1 / (2 : ℝ) ^ L) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  exact ge_of_tendsto' hlim hL

end Limits

section Uniform

/-- The fractional parts of the terms of `u` are *uniformly distributed modulo one*: for every
interval `[a, b) ⊆ [0, 1]`, the proportion of `n < N` with `Int.fract (u n) ∈ [a, b)` tends to
the length `b - a`. -/
def IsUniformlyDistributedModOne (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ ↦ (((range N).filter fun n ↦ Int.fract (u n) ∈ Set.Ico a b).card : ℝ) / N)
      atTop (𝓝 (b - a))

/-- Uniform distribution modulo one only depends on the fractional parts. -/
theorem isUniformlyDistributedModOne_congr {u v : ℕ → ℝ}
    (h : ∀ n, Int.fract (u n) = Int.fract (v n)) :
    IsUniformlyDistributedModOne u ↔ IsUniformlyDistributedModOne v := by
  simp only [IsUniformlyDistributedModOne, h]

/-- For a sequence in `[0, 1)`, uniform distribution modulo one means that for every `t ∈ [0, 1]`
the proportion of `n < N` with `u n < t` tends to `t`. -/
theorem isUniformlyDistributedModOne_iff_of_mem_Ico {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Set.Ico 0 1) :
    IsUniformlyDistributedModOne u ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Tendsto (fun N : ℕ ↦ (((range N).filter fun n ↦ u n < t).card : ℝ) / N) atTop (𝓝 t) := by
  have hf (n : ℕ) : Int.fract (u n) = u n := Int.fract_eq_self.mpr (hu n)
  simp only [IsUniformlyDistributedModOne, hf]
  refine ⟨fun h t ht0 ht1 ↦ ?_, fun h a b ha hab hb ↦ ?_⟩
  · have := h 0 t le_rfl ht0 ht1
    rw [sub_zero] at this
    refine this.congr fun N ↦ ?_
    congr 3
    exact filter_congr fun n _ ↦ by simp [(hu n).1]
  · refine ((h b (ha.trans hab) hb).sub (h a ha (hab.trans hb))).congr fun N ↦ ?_
    rw [← sub_div]
    congr 1
    have hsplit := card_filter_add_card_filter_not (s := (range N).filter fun n ↦ u n < b)
      (fun n ↦ u n < a)
    rw [filter_filter, filter_filter] at hsplit
    have e1 : ((range N).filter fun n ↦ u n < b ∧ u n < a) = (range N).filter fun n ↦ u n < a :=
      filter_congr fun n _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hab, h⟩⟩
    have e2 : ((range N).filter fun n ↦ u n < b ∧ ¬ u n < a) =
        (range N).filter fun n ↦ u n ∈ Set.Ico a b :=
      filter_congr fun n _ ↦ by rw [Set.mem_Ico, not_lt, and_comm]
    rw [e1, e2] at hsplit
    rw [← hsplit]
    push_cast
    ring

variable {d : ℕ → ℕ}

/-- The integer with binary digits `d n, …, d (n + L - 1)`, the integer part of `2 ^ L Tₙ`. -/
private def prefixValue (d : ℕ → ℕ) (n L : ℕ) : ℕ := ∑ i ∈ range L, d (n + i) * 2 ^ (L - 1 - i)

private theorem prefixValue_lt (hd : ∀ k, d k ≤ 1) (n L : ℕ) : prefixValue d n L < 2 ^ L := by
  rw [prefixValue, ← finFunctionFinEquiv_revWord hd]
  exact Fin.is_lt _

/-- For a normal digit sequence, each value of the integer formed by `L` consecutive digits has
frequency `2 ^ (-L)`. -/
private theorem tendsto_card_prefixValue_eq (hd : ∀ k, d k ≤ 1) (hN : IsNormalSeq 2 d) {L v : ℕ}
    (hv : v < 2 ^ L) :
    Tendsto (fun N : ℕ ↦ (((range N).filter fun n ↦ prefixValue d n L = v).card : ℝ) / N)
      atTop (𝓝 (1 / 2 ^ L)) := by
  set f : Fin L → Fin 2 := finFunctionFinEquiv.symm ⟨v, hv⟩
  have hfv : (finFunctionFinEquiv f : ℕ) = v := by simp [f]
  have h := hN L (fun i ↦ f i.rev) fun i ↦ (f i.rev).is_lt
  push_cast at h
  refine h.congr fun N ↦ ?_
  rw [wordCount]
  congr 2
  refine congrArg card (filter_congr fun n _ ↦ ?_)
  rw [prefixValue, ← hfv, sum_eq_finFunctionFinEquiv_iff hd]

/-- Counting the tails below a dyadic number `k / 2 ^ L` amounts to counting the values of the
integers formed by `L` consecutive digits. -/
private theorem card_binaryTail_lt_eq_sum (hd : ∀ k, d k ≤ 1) (h1 : ∀ n, binaryTail d n < 1)
    (N L k : ℕ) :
    ((range N).filter fun n ↦ binaryTail d n < k / 2 ^ L).card =
      ∑ v ∈ range k, ((range N).filter fun n ↦ prefixValue d n L = v).card := by
  have e (n : ℕ) : binaryTail d n < k / 2 ^ L ↔ prefixValue d n L < k :=
    binaryTail_lt_div_two_pow_iff hd (h1 (n + L)) k
  rw [filter_congr fun n _ ↦ e n, card_eq_sum_card_fiberwise (f := fun n ↦ prefixValue d n L)
    (t := range k) fun n hn ↦ mem_range.mpr (mem_filter.mp hn).2]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun n _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
  change prefixValue d n L < k
  exact h ▸ mem_range.mp hv

/-- For a normal digit sequence, the proportion of tails below `k / 2 ^ L` tends to `k / 2 ^ L`. -/
private theorem tendsto_card_binaryTail_lt_div_two_pow (hd : ∀ k, d k ≤ 1)
    (h1 : ∀ n, binaryTail d n < 1) (hN : IsNormalSeq 2 d) {L k : ℕ} (hk : k ≤ 2 ^ L) :
    Tendsto (fun N : ℕ ↦ (((range N).filter fun n ↦ binaryTail d n < k / 2 ^ L).card : ℝ) / N)
      atTop (𝓝 (k / 2 ^ L)) := by
  simp only [card_binaryTail_lt_eq_sum hd h1, Nat.cast_sum, sum_div]
  have h := tendsto_finsetSum (range k) fun v hv ↦
    tendsto_card_prefixValue_eq hd hN (L := L) ((mem_range.mp hv).trans_le hk)
  rwa [sum_const, card_range, nsmul_eq_mul, mul_one_div] at h

/-- For a normal digit sequence whose tails are all below `1`, the tails are uniformly distributed
in `[0, 1]`. -/
private theorem isUniformlyDistributedModOne_binaryTail_of_isNormalSeq (hd : ∀ k, d k ≤ 1)
    (h1 : ∀ n, binaryTail d n < 1) (hN : IsNormalSeq 2 d) :
    IsUniformlyDistributedModOne (binaryTail d) := by
  rw [isUniformlyDistributedModOne_iff_of_mem_Ico fun n ↦ ⟨(binaryTail_mem_Icc hd n).1, h1 n⟩]
  intro t ht0 ht1
  rcases ht1.eq_or_lt with rfl | ht1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [filter_true_of_mem fun n _ ↦ h1 n, card_range, div_self (by positivity)]
  -- `m / 2 ^ L ≤ t < (m + 1) / 2 ^ L` for `m = ⌊2 ^ L t⌋`, and both bounds are dyadic.
  have hfloor (L : ℕ) : (⌊t * 2 ^ L⌋₊ : ℝ) / 2 ^ L ≤ t ∧ t < (⌊t * 2 ^ L⌋₊ + 1 : ℝ) / 2 ^ L ∧
      ⌊t * 2 ^ L⌋₊ + 1 ≤ 2 ^ L := by
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    refine ⟨(div_le_iff₀ h2).mpr (Nat.floor_le (by positivity)),
      (lt_div_iff₀ h2).mpr (Nat.lt_floor_add_one _), Nat.succ_le_of_lt ?_⟩
    rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith
  have hmono {s s' : ℝ} (hs : s ≤ s') (N : ℕ) :
      (((range N).filter fun n ↦ binaryTail d n < s).card : ℝ) / N ≤
        (((range N).filter fun n ↦ binaryTail d n < s').card : ℝ) / N := by
    gcongr
  have hpow {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, 1 / (2 : ℝ) ^ L < ε := by
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨L, by rwa [one_div_pow] at hL⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hpow (sub_pos.mpr ha)
    obtain ⟨hlo, hhi, -⟩ := hfloor L
    have hlim := tendsto_card_binaryTail_lt_div_two_pow hd h1 hN (L := L)
      (k := ⌊t * 2 ^ L⌋₊) (by have := (hfloor L).2.2; omega)
    have ha' : a < (⌊t * 2 ^ L⌋₊ : ℝ) / 2 ^ L := by
      rw [add_div, one_div] at hhi
      rw [one_div] at hL
      linarith
    filter_upwards [hlim.eventually (lt_mem_nhds ha')] with N hN
    exact hN.trans_le (hmono hlo N)
  · obtain ⟨L, hL⟩ := hpow (sub_pos.mpr hb)
    obtain ⟨hlo, hhi, hle⟩ := hfloor L
    have hlim := tendsto_card_binaryTail_lt_div_two_pow hd h1 hN (L := L)
      (k := ⌊t * 2 ^ L⌋₊ + 1) hle
    push_cast at hlim
    have hb' : (⌊t * 2 ^ L⌋₊ + 1 : ℝ) / 2 ^ L < b := by
      rw [add_div, one_div] at hhi ⊢
      rw [one_div] at hL
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hb')] with N hN
    exact (hmono hhi.le N).trans_lt hN

/-- If the tails are uniformly distributed in `[0, 1]` and all below `1`, the digit sequence is
normal: a word occurs at position `n` exactly when `Tₙ` lies in the corresponding dyadic
interval. -/
private theorem isNormalSeq_of_isUniformlyDistributedModOne_binaryTail (hd : ∀ k, d k ≤ 1)
    (h1 : ∀ n, binaryTail d n < 1) (hU : IsUniformlyDistributedModOne (binaryTail d)) :
    IsNormalSeq 2 d := by
  intro L w hw
  set f : Fin L → Fin 2 := fun i ↦ ⟨w i.rev, hw _⟩
  set v : ℕ := (finFunctionFinEquiv f : ℕ)
  have hv : v + 1 ≤ 2 ^ L := (finFunctionFinEquiv f).is_lt
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have h := hU (v / 2 ^ L) ((v + 1) / 2 ^ L) (by positivity) (by gcongr; linarith)
    ((div_le_one h2).mpr (by exact_mod_cast hv))
  rw [← sub_div, add_sub_cancel_left] at h
  push_cast
  refine h.congr fun N ↦ ?_
  congr 3
  refine filter_congr fun n _ ↦ ?_
  have hlt (m : ℕ) := binaryTail_lt_div_two_pow_iff hd (h1 (n + L)) (n := n) m
  have hiff : (∀ i : Fin L, d (n + i) = w i) ↔ prefixValue d n L = v := by
    rw [prefixValue, sum_eq_finFunctionFinEquiv_iff hd]
    simp only [f, Fin.rev_rev]
  rw [Int.fract_eq_self.mpr ⟨(binaryTail_mem_Icc hd n).1, h1 n⟩, Set.mem_Ico, ← not_lt,
    show ((v : ℝ) + 1) = ((v + 1 : ℕ) : ℝ) by push_cast; rfl, hlt, hlt, hiff, ← prefixValue]
  omega

/-- **Normality and uniform distribution.** For a binary digit sequence none of whose tails is
`1` (that is, which is not eventually `1`), the normalized errors `binaryTail d n` are uniformly
distributed in `[0, 1]` if and only if the digit sequence is normal in base `2`. -/
theorem isUniformlyDistributedModOne_binaryTail_iff (hd : ∀ k, d k ≤ 1)
    (h1 : ∀ n, binaryTail d n < 1) :
    IsUniformlyDistributedModOne (binaryTail d) ↔ IsNormalSeq 2 d :=
  ⟨isNormalSeq_of_isUniformlyDistributedModOne_binaryTail hd h1,
    isUniformlyDistributedModOne_binaryTail_of_isNormalSeq hd h1⟩

/-- **Borel's criterion in base `2`.** For a binary digit sequence that is not eventually `1`,
with value `x`, the sequence `2 ^ n x` is uniformly distributed modulo one if and only if the
digit sequence is normal in base `2`. -/
theorem isUniformlyDistributedModOne_two_pow_mul_tsum_iff (hd : ∀ k, d k ≤ 1)
    (h1 : ∀ n, binaryTail d n < 1) :
    IsUniformlyDistributedModOne (fun n ↦ 2 ^ n * ∑' k, (d k : ℝ) / 2 ^ (k + 1)) ↔
      IsNormalSeq 2 d := by
  rw [isUniformlyDistributedModOne_congr fun n ↦
    (fract_two_pow_mul_tsum_eq_binaryTail hd (h1 n)).trans
      (Int.fract_eq_self.mpr ⟨(binaryTail_mem_Icc hd n).1, h1 n⟩).symm]
  exact isUniformlyDistributedModOne_binaryTail_iff hd h1

/-- Every word over `{0, 1}` occurs in a normal binary digit sequence. -/
theorem IsNormalSeq.exists_forall_eq (hN : IsNormalSeq 2 d) {L : ℕ} (w : Fin L → ℕ)
    (hw : ∀ i, w i < 2) : ∃ n, ∀ i : Fin L, d (n + i) = w i := by
  by_contra hne
  have h0 (N : ℕ) : wordCount d w N = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n _ hn ↦ hne ⟨n, hn⟩)
  have h := hN L w hw
  simp only [h0, Nat.cast_zero, zero_div] at h
  exact (by positivity : (0 : ℝ) < 1 / ((2 : ℕ) : ℝ) ^ L).ne
    (tendsto_nhds_unique tendsto_const_nhds h)

/-- A normal binary digit sequence contains arbitrarily long runs of every digit. -/
theorem IsNormalSeq.exists_forall_lt_eq (hN : IsNormalSeq 2 d) {c : ℕ} (hc : c < 2) (L : ℕ) :
    ∃ n, ∀ i < L, d (n + i) = c := by
  obtain ⟨n, hn⟩ := hN.exists_forall_eq (L := L) (fun _ ↦ c) fun _ ↦ hc
  exact ⟨n, fun i hi ↦ hn ⟨i, hi⟩⟩

/-- No tail of a normal binary digit sequence is `1`. -/
theorem IsNormalSeq.binaryTail_lt_one (hd : ∀ k, d k ≤ 1) (hN : IsNormalSeq 2 d) (n : ℕ) :
    binaryTail d n < 1 := by
  refine (binaryTail_mem_Icc hd n).2.lt_of_ne fun h ↦ ?_
  have hones := (binaryTail_eq_one_iff hd).mp h
  obtain ⟨m, hm⟩ := hN.exists_forall_lt_eq (c := 0) two_pos (n + 1)
  have := hm n (by omega)
  have hn := hones (m + n - n)
  rw [show n + (m + n - n) = m + n by omega] at hn
  omega

/-- For a normal binary digit sequence, the digit `1` has density `1 / 2`. -/
theorem IsNormalSeq.tendsto_sum_div (hd : ∀ k, d k ≤ 1) (hN : IsNormalSeq 2 d) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k : ℝ)) / n) atTop (𝓝 (1 / 2)) := by
  have h := hN 1 (fun _ ↦ 1) fun _ ↦ one_lt_two
  push_cast at h
  rw [pow_one] at h
  refine h.congr fun n ↦ ?_
  congr 1
  rw [wordCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd k) with h | h <;> simp [h]

/-- **Borel's criterion for normal numbers in base `2`**, one direction: if `x` is normal in
base `2`, then `2 ^ n x` is uniformly distributed modulo one. -/
theorem Real.IsNormal.isUniformlyDistributedModOne_two_pow_mul {x : ℝ} (hx : x.IsNormal 2) :
    IsUniformlyDistributedModOne (fun n ↦ 2 ^ n * x) := by
  obtain ⟨d, hd2, rfl, hN⟩ := hx
  have hd (k : ℕ) : d k ≤ 1 := Nat.le_of_lt_succ (hd2 k)
  push_cast
  exact (isUniformlyDistributedModOne_two_pow_mul_tsum_iff hd (hN.binaryTail_lt_one hd)).mpr hN

end Uniform

section Rokicki

open RokickiConstant Real

namespace Real

/-- Infinitely many odd primes are `a` modulo `4`, for `a = 1, 3`: the digits of `ρ` contain
infinitely many `0`s and `1`s (Dirichlet's theorem). -/
theorem exists_rokickiDigit_eq {c : ℕ} (hc : c < 2) (n : ℕ) : ∃ k, rokickiDigit (n + k) = c := by
  have hcop : (2 * c + 1).Coprime 4 := by interval_cases c <;> decide
  obtain ⟨p, hp, hpp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq (Nat.nth Nat.Prime n)
    (by norm_num) hcop
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hpp
  have hlt : n < Nat.count Nat.Prime p := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, hj]
    exact hp
  refine ⟨Nat.count Nat.Prime p - 1 - n, ?_⟩
  have hidx : n + (Nat.count Nat.Prime p - 1 - n) + 1 = Nat.count Nat.Prime p := by omega
  have hmod : p % 4 = 2 * c + 1 := by
    rw [Nat.ModEq] at hpmod
    rw [hpmod]
    interval_cases c <;> rfl
  interval_cases c
  · rw [rokickiDigit_eq_zero_iff, hidx, hj, hmod]
  · rw [rokickiDigit_eq_one_iff, hidx, hj, hmod]

/-- No tail of the expansion of `ρ` is `1`: infinitely many odd primes are `1` modulo `4`. -/
theorem binaryTail_rokickiDigit_lt_one (n : ℕ) : binaryTail rokickiDigit n < 1 := by
  refine (binaryTail_mem_Icc rokickiDigit_le_one n).2.lt_of_ne fun h ↦ ?_
  obtain ⟨k, hk⟩ := exists_rokickiDigit_eq (c := 0) two_pos n
  rw [(binaryTail_eq_one_iff rokickiDigit_le_one).mp h k] at hk
  exact one_ne_zero hk

/-- No tail of the expansion of `ρ` is `0`: infinitely many odd primes are `3` modulo `4`. -/
theorem binaryTail_rokickiDigit_pos (n : ℕ) : 0 < binaryTail rokickiDigit n := by
  refine (binaryTail_mem_Icc rokickiDigit_le_one n).1.lt_of_ne' fun h ↦ ?_
  obtain ⟨k, hk⟩ := exists_rokickiDigit_eq (c := 1) one_lt_two n
  rw [(binaryTail_eq_zero_iff rokickiDigit_le_one).mp h k] at hk
  exact zero_ne_one hk

/-- **Mean of the normalized errors of `ρ`.** If the odd primes are `3` modulo `4` with density
`1 / 2` (as the prime number theorem in arithmetic progressions gives), the mean of the first `N`
normalized errors of `ρ` tends to `1 / 2`. -/
theorem tendsto_sum_binaryTail_rokickiDigit_div
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (rokickiDigit k : ℝ)) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, binaryTail rokickiDigit n) / N) atTop (𝓝 (1 / 2)) :=
  tendsto_sum_binaryTail_div rokickiDigit_le_one h

end Real

/-- **Runs of congruent consecutive primes modulo `q`**: for every `L` there are `L` consecutive
primes `pₘ, …, pₘ₊L₋₁` (with `p₀ = 2`) all congruent to `a` modulo `q`. Shiu (2000) proved this
whenever `a` is coprime to `q`. -/
def ConsecutivePrimesRuns (q a : ℕ) : Prop :=
  ∀ L, ∃ m, ∀ i < L, Nat.nth Nat.Prime (m + i) % q = a

/-- Runs of consecutive primes that are `a` modulo `4` give runs of the corresponding digit of
`ρ`. -/
theorem ConsecutivePrimesRuns.exists_forall_lt_rokickiDigit_eq {a c : ℕ}
    (h : ConsecutivePrimesRuns 4 a) (hac : ∀ k, rokickiDigit k = c ↔ oddPrime k % 4 = a) (L : ℕ) :
    ∃ n, ∀ i < L, rokickiDigit (n + i) = c := by
  obtain ⟨m, hm1, hm⟩ := (frequently_forall_lt_of_forall_exists
    (P := fun j ↦ Nat.nth Nat.Prime j % 4 = a) h L).forall_exists_of_atTop 1
  refine ⟨m - 1, fun i hi ↦ (hac _).mpr ?_⟩
  rw [oddPrime, show m - 1 + i + 1 = m + i by omega]
  exact hm i hi

namespace Real

/-- **Upper limit of the normalized errors of `ρ`.** If there are arbitrarily long runs of
consecutive primes `3` modulo `4` (Shiu's theorem), the fractional parts of `2 ^ n ρ` have upper
limit `1`. -/
theorem limsup_binaryTail_rokickiDigit_eq_one (h : ConsecutivePrimesRuns 4 3) :
    limsup (binaryTail rokickiDigit) atTop = 1 :=
  limsup_binaryTail_eq_one rokickiDigit_le_one
    (h.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_one_iff)

/-- **Lower limit of the normalized errors of `ρ`.** If there are arbitrarily long runs of
consecutive primes `1` modulo `4` (Shiu's theorem), the fractional parts of `2 ^ n ρ` have lower
limit `0`. -/
theorem liminf_binaryTail_rokickiDigit_eq_zero (h : ConsecutivePrimesRuns 4 1) :
    liminf (binaryTail rokickiDigit) atTop = 0 :=
  liminf_binaryTail_eq_zero rokickiDigit_le_one
    (h.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_zero_iff)

/-- For Rokicki's constant, the existence of a normal binary expansion is the normality of its own
digit sequence. -/
theorem isNormal_rokickiConstant_iff_isNormalSeq :
    rokickiConstant.IsNormal 2 ↔ IsNormalSeq 2 rokickiDigit := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨rokickiDigit, fun k ↦ Nat.lt_succ_of_le (rokickiDigit_le_one k),
    by simp [rokickiConstant], h⟩⟩
  have := h.isUniformlyDistributedModOne_two_pow_mul
  rwa [rokickiConstant, isUniformlyDistributedModOne_two_pow_mul_tsum_iff rokickiDigit_le_one
    binaryTail_rokickiDigit_lt_one] at this

/-- **Uniform distribution and normality of `ρ`.** The fractional parts of `2 ^ n ρ` are
uniformly distributed modulo one if and only if `ρ` is normal in base `2`. -/
theorem isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff_isNormal :
    IsUniformlyDistributedModOne (fun n ↦ 2 ^ n * rokickiConstant) ↔
      rokickiConstant.IsNormal 2 := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq, rokickiConstant]
  exact isUniformlyDistributedModOne_two_pow_mul_tsum_iff rokickiDigit_le_one
    binaryTail_rokickiDigit_lt_one

/-- The normalized errors `binaryTail rokickiDigit n` of `ρ` are uniformly distributed in `[0, 1]`
if and only if `ρ` is normal in base `2`. -/
theorem isUniformlyDistributedModOne_binaryTail_rokickiDigit_iff_isNormal :
    IsUniformlyDistributedModOne (binaryTail rokickiDigit) ↔ rokickiConstant.IsNormal 2 := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq]
  exact isUniformlyDistributedModOne_binaryTail_iff rokickiDigit_le_one
    binaryTail_rokickiDigit_lt_one

/-- The units of `ZMod 4` are `1` and `3`. -/
private theorem eq_one_or_eq_three_of_isUnit {a : ZMod 4} (ha : IsUnit a) : a = 1 ∨ a = 3 := by
  rw [isUnit_iff_exists_inv] at ha
  revert a
  decide

/-- **Converse of conditional normality.** If Rokicki's constant is normal in base `2`, the
residue patterns of consecutive primes modulo `4` are equidistributed. -/
theorem consecutivePrimesEquidistributed_of_isNormal_rokickiConstant
    (h : rokickiConstant.IsNormal 2) : ConsecutivePrimesEquidistributed 4 := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq] at h
  intro L a ha
  set w : Fin L → ℕ := fun i ↦ if a i = 3 then 1 else 0
  have hw : ∀ i, w i < 2 := fun i ↦ by simp only [w]; split_ifs <;> norm_num
  have haw (i : Fin L) : a i = if w i = 1 then 3 else 1 := by
    rcases eq_one_or_eq_three_of_isUnit (ha i) with h | h <;> simp [w, h]
  have hlim := h L w hw
  have htot : Nat.totient 4 = 2 := by decide
  rw [htot]
  set P : ℕ → Prop := fun m ↦ ∀ i : Fin L, ((Nat.nth Nat.Prime (m + i) : ℕ) : ZMod 4) = a i
  set c : ℕ → ℕ := fun n ↦ ((range n).filter P).card
  have hwc (n : ℕ) : wordCount rokickiDigit w n = ((range n).filter fun k ↦ P (k + 1)).card := by
    unfold wordCount
    refine congrArg card (filter_congr fun m _ ↦ ?_)
    rw [rokickiDigit_word_iff w hw m]
    simp only [P, ← haw, Nat.add_right_comm m 1]
  set ℓ : ℝ := 1 / ((2 : ℕ) : ℝ) ^ L
  have hle (n : ℕ) := card_filter_range_succ_le P n
  have hdiv : Tendsto (fun n : ℕ ↦ (wordCount rokickiDigit w n : ℝ) / (n + 1 : ℕ)) atTop
      (𝓝 (ℓ * 1)) := by
    refine (hlim.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [mul_one] at hdiv
  have hdiv' : Tendsto (fun n : ℕ ↦ (wordCount rokickiDigit w n : ℝ) / (n + 1 : ℕ) +
      1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (ℓ + 0)) :=
    hdiv.add ((tendsto_one_div_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at hdiv'
  have hc : Tendsto (fun n : ℕ ↦ (c (n + 1) : ℝ) / (n + 1 : ℕ)) atTop (𝓝 ℓ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hdiv hdiv' (fun n ↦ ?_) (fun n ↦ ?_)
    · gcongr
      rw [hwc]
      exact_mod_cast (hle n).2
    · rw [← add_div]
      gcongr
      rw [hwc]
      exact_mod_cast (hle n).1
  exact (tendsto_add_atTop_iff_nat 1).mp hc

/-- **Normality of `ρ` and consecutive primes.** Rokicki's constant is normal in base `2` if and
only if the residue patterns of consecutive primes modulo `4` are equidistributed. -/
theorem isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed :
    rokickiConstant.IsNormal 2 ↔ ConsecutivePrimesEquidistributed 4 :=
  ⟨consecutivePrimesEquidistributed_of_isNormal_rokickiConstant,
    isNormal_rokickiConstant_of_consecutivePrimesEquidistributed⟩

/-- **Uniform distribution of the normalized errors of `ρ` and consecutive primes.** The
fractional parts of `2 ^ n ρ` are uniformly distributed modulo one if and only if the residue
patterns of consecutive primes modulo `4` are equidistributed. -/
theorem isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff :
    IsUniformlyDistributedModOne (fun n ↦ 2 ^ n * rokickiConstant) ↔
      ConsecutivePrimesEquidistributed 4 := by
  rw [isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff_isNormal,
    isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed]

/-- If `ρ` is normal in base `2`, its normalized errors have upper limit `1` and lower
limit `0`, and mean `1 / 2`. -/
theorem IsNormal.limsup_liminf_tendsto_sum_binaryTail_rokickiDigit
    (h : rokickiConstant.IsNormal 2) :
    limsup (binaryTail rokickiDigit) atTop = 1 ∧ liminf (binaryTail rokickiDigit) atTop = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, binaryTail rokickiDigit n) / N) atTop
        (𝓝 (1 / 2)) := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq] at h
  exact ⟨limsup_binaryTail_eq_one rokickiDigit_le_one (h.exists_forall_lt_eq one_lt_two),
    liminf_binaryTail_eq_zero rokickiDigit_le_one (h.exists_forall_lt_eq two_pos),
    tendsto_sum_binaryTail_rokickiDigit_div (h.tendsto_sum_div rokickiDigit_le_one)⟩

end Real

end Rokicki
