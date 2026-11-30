/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdDecodingTargets
import research.PrimeThresholdRemainders

/-! # No carries through any fixed number of initial prime-count thresholds -/

open Filter Finset
open scoped Topology
namespace RokickiConstant.ErdosPrimeSeries

private theorem eventually_strict (h : ℕ) :
    ∀ᶠ k : ℕ in atTop, StrictMonoOn (thresholdIndex k) (Set.Iic h) := by
  induction h with
  | zero => exact Eventually.of_forall fun _ _ ha _ hb hlt ↦ by simp_all
  | succ h ih =>
    have hg := (tendsto_primeCounting_interval (a := h + 1) (by omega)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two)
    filter_upwards [ih, hg (eventually_ge_atTop 1)] with k hk hg
    change 1 ≤ thresholdIndex k (h+1) - thresholdIndex k h at hg
    intro i hi j hj hij
    change i ≤ h+1 at hi
    change j ≤ h+1 at hj
    by_cases hlast : j = h+1
    · subst j
      have hle := Nat.monotone_primeCounting
        (Nat.mul_le_mul_right (2^k) (by omega : i+1 ≤ h+1))
      change thresholdIndex k i ≤ thresholdIndex k h at hle
      omega
    · exact hk (by simpa using (show i ≤ h by omega)) (by simpa using (show j ≤ h by omega)) hij

/-- An explicit no-carry condition suffices at any bit depth. -/
theorem threshold_floor_of_tail_lt {k h : ℕ} (hk : 1 ≤ k)
    (ht : (∑' n, thresholdMass k (h + n)) < 2 * thresholdMass k h) :
    ⌊(2 : ℝ) ^ thresholdIndex k h * ((primeSeries - bitSection k) / 2 ^ k)⌋ =
      ∑ j ∈ range (h + 1), (2 : ℤ) ^ (thresholdIndex k h - thresholdIndex k j) := by
  let A := thresholdIndex k h
  let Z : ℤ := ∑ j ∈ range h, 2 ^ (A - thresholdIndex k j)
  let R : ℝ := ∑' n, thresholdMass k (h+n)
  have hp : (0 : ℝ) < 2^A := by positivity
  have h1 : 1 ≤ (2 : ℝ)^A * R := by
    have hs : Summable fun n ↦ thresholdMass k (h+n) :=
      (hasSum_thresholdMass hk).summable.comp_injective (fun _ _ he ↦ by omega)
    have hl := hs.le_tsum 0 (fun _ _ ↦ by unfold thresholdMass; positivity)
    simp only [Nat.add_zero] at hl
    change 1 / (2 : ℝ)^A ≤ R at hl
    exact (div_le_iff₀ hp).mp hl |>.trans_eq (mul_comm _ _)
  have h2 : (2 : ℝ)^A * R < 2 := by
    change R < 2 * (1 / (2 : ℝ)^A) at ht
    rw [← div_eq_mul_one_div, lt_div_iff₀ hp] at ht
    linarith
  have hsum := (hasSum_thresholdMass hk).summable.sum_add_tsum_nat_add h
  have he : (2 : ℝ)^A * (∑ j ∈ range h, thresholdMass k j) = Z := by
    simp only [Z, mul_sum, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
    apply sum_congr rfl
    intro j hj
    have hle : thresholdIndex k j ≤ A := Nat.monotone_primeCounting
      (Nat.mul_le_mul_right _ (by have := mem_range.mp hj; omega))
    change (2 : ℝ)^A * (1/2^thresholdIndex k j) = _
    rw [← div_eq_mul_one_div, div_eq_mul_inv, ← pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hle]
  rw [positiveThresholdIdentity k hk, mul_div_cancel_left₀ _ (by positivity)]
  change ⌊(2 : ℝ)^A * _⌋ = _
  rw [← hsum, mul_add, he, Finset.sum_range_succ, Nat.sub_self, pow_zero]
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_add, Int.cast_one]
  have hr : (∑' i, thresholdMass k (i+h)) = R := tsum_congr fun i ↦ by simp [Nat.add_comm]
  rw [hr]
  dsimp only [Z] at *
  push_cast
  constructor <;> linarith

/-- For each fixed prefix length the normalized omitted value has exactly the indicated
prime counts as its first binary one positions, for all sufficiently large depths. -/
theorem thresholdPrefixDecoding : ThresholdPrefixDecoding := by
  intro h
  have ht := (positiveThresholdRemainders h).eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_strict h, ht, eventually_ge_atTop 1] with k hs ht hk
  have hp : 0 < thresholdMass k h := by unfold thresholdMass; positivity
  exact ⟨hs,threshold_floor_of_tail_lt hk ((div_lt_iff₀ hp).mp ht)⟩

end RokickiConstant.ErdosPrimeSeries
