/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdDecoding

/-! # Uniform control of carries over growing numbers of thresholds -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.ErdosPrimeSeries

/-- The exact first h+1 binary positions, including their distinctness. -/
def decodesThrough (k h : ℕ) : Prop :=
  StrictMonoOn (thresholdIndex k) (Set.Iic h) ∧
    ⌊(2 : ℝ) ^ thresholdIndex k h * ((primeSeries - bitSection k) / 2 ^ k)⌋ =
      ∑ j ∈ range (h + 1), (2 : ℤ) ^ (thresholdIndex k h - thresholdIndex k j)

/-- Enough primes in every one of the first bins prevent all later thresholds
from carrying into their digit positions. -/
theorem eventually_decodesThrough_of_gaps : ∀ᶠ k : ℕ in atTop, ∀ h : ℕ,
    (∀ j ≤ h, 2 * (j + 2) < 2 ^ (thresholdIndex k (j+1) - thresholdIndex k j)) →
    decodesThrough k h := by
  filter_upwards [eventually_threshold_tsum_le, eventually_ge_atTop 1] with k htail hk
  intro h hg
  have hmono : StrictMonoOn (thresholdIndex k) (Set.Iic h) := by
    intro i hi j hj hij
    have hs := hg i (show i ≤ h from hi)
    have hh : thresholdIndex k i < thresholdIndex k (i+1) := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn, pow_zero] at hs
      omega
    exact hh.trans_le (Nat.monotone_primeCounting (Nat.mul_le_mul_right _ (by omega : i+1+1 ≤ j+1)))
  refine ⟨hmono,threshold_floor_of_tail_lt hk ?_⟩
  have hle := htail (h+1)
  have hp : (0:ℝ) < 2 ^ thresholdIndex k h := by positivity
  have hp' : (0:ℝ) < 2 ^ thresholdIndex k (h+1) := by positivity
  have ha : thresholdIndex k h ≤ thresholdIndex k (h+1) := Nat.monotone_primeCounting
    (Nat.mul_le_mul_right _ (by omega : h+1 ≤ h+1+1))
  have hnum : (2:ℝ) * (h+2) < 2^(thresholdIndex k (h+1)-thresholdIndex k h) := by
    exact_mod_cast hg h le_rfl
  rw [pow_sub₀ _ (by norm_num) ha, ← div_eq_mul_inv, lt_div_iff₀ hp] at hnum
  have he : (2:ℝ) * (h+1+1 : ℕ) * thresholdMass k (h+1) < thresholdMass k h := by
    change _ * (1/2 ^ thresholdIndex k (h+1)) < 1 / 2 ^ thresholdIndex k h
    rw [← div_eq_mul_one_div,div_lt_div_iff₀ hp' hp]
    push_cast
    linarith
  have hs := ((hasSum_thresholdMass hk).summable.comp_injective
    (fun i j (hh : h+i = h+j) ↦ by omega)).tsum_eq_zero_add
  change (∑' n, thresholdMass k (h+n)) = thresholdMass k h +
    ∑' n, thresholdMass k (h+(n+1)) at hs
  rw [hs]
  have hlt := hle.trans_lt he
  have hshift : (∑' n, thresholdMass k (h+(n+1))) =
      ∑' n, thresholdMass k (h+1+n) := tsum_congr fun n ↦ by congr 1; omega
  rw [hshift]
  linarith

/-- A convenient integer prime count sufficient simultaneously for all h ≤ 2^k. -/
theorem eventually_decodesThrough_of_bin_counts : ∀ᶠ k : ℕ in atTop, ∀ h ≤ 2^k,
    (∀ j ≤ h, k+4 ≤ thresholdIndex k (j+1) - thresholdIndex k j) →
    decodesThrough k h := by
  filter_upwards [eventually_decodesThrough_of_gaps] with k hk
  intro h hh hc
  apply hk
  intro j hj
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hc j hj)
  rw [pow_add] at hpow
  have hp : 0 < 2^k := by positivity
  omega

end RokickiConstant.ErdosPrimeSeries
