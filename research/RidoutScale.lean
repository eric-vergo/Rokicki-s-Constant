/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutBoundaryTargets
import research.MixedHeight

/-! # Converting the one-place inequality to a bound for two integer coordinates -/

open Real Finset Filter
namespace RokickiConstant.ThirdGrid
open MixedPower

private theorem strip_two (a : ℤ) (ha : a ≠ 0) :
    (outside {2} a : ℝ) * (2:ℝ)^a.natAbs.factorization 2 = |(a:ℝ)| := by
  have h : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hd : outside {2} a * 2^a.natAbs.factorization 2 = a.natAbs := by
    rw [outside]
    have hp := Nat.prod_primeFactors_pow_factorization h
    by_cases ht : 2 ∈ a.natAbs.primeFactors
    · rw [← prod_sdiff (singleton_subset_iff.mpr ht), prod_singleton] at hp
      exact hp.symm
    · have h0 : ¬ 2 ∣ a.natAbs := fun hv ↦
        ht (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hv,h⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd h0, pow_zero, mul_one]
      simpa [sdiff_singleton_eq_erase, erase_eq_of_notMem ht] using hp.symm
  have he := congrArg (fun n : ℕ ↦ (n:ℝ)) hd
  simpa using he

private theorem strip_two_bounds (a : ℤ) (ha : a ≠ 0) :
    (outside {2} a : ℝ) ≤ |(a:ℝ)| ∧ (2:ℝ)^a.natAbs.factorization 2 ≤ |(a:ℝ)| := by
  rw [← strip_two a ha]
  exact ⟨le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)),
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast outside_pos {2} a)⟩

theorem scale_two {x δ : ℝ} {r : ℚ} {side : Bool} (hδ : 0 < δ) (hd : 1 < r.den)
    (he : |x - r| / (2 : ℝ) ^ (valuationEntry side r).factorization 2 <
      1 / (r.den : ℝ) ^ (2 + δ)) :
    r.num ≠ 0 ∧ x ≠ 0 ∧ |(r.num : ℝ)| ≤ (2 * |x| + 1) * r.den ∧
      |x * r.den - r.num| * ((outside {2} r.num : ℝ) * outside {2} r.den) ≤
        |(r.num : ℝ)| / (r.den : ℝ)^δ := by
  have ha : r.num ≠ 0 := by
    intro hz
    have heq : r = 0 := by rw [← r.num_div_den, hz]; simp
    simp [heq] at hd
  have hd₂ : (2:ℝ) ≤ r.den := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < r.den := by linarith
  have hd' : (r.den:ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have ha₁ : (1:ℝ) ≤ |(r.num:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  let T := (2:ℝ) ^ (valuationEntry side r).factorization 2
  have ht : 0 < T := by unfold T; positivity
  have hb : T ≤ |(r.num:ℝ)| + r.den ∧ T ≤ |(r.num:ℝ)| * r.den ∧
      (outside {2} r.num : ℝ) * outside {2} r.den * T ≤ |(r.num:ℝ)| * r.den := by
    have h₁ := strip_two_bounds r.num ha
    have h₂ := strip_two_bounds r.den hd'
    have h₃ := strip_two r.den hd'
    simp only [Int.natAbs_natCast, Int.cast_natCast, abs_of_pos hd₀] at h₂ h₃
    cases side
    · exact ⟨by dsimp [T, valuationEntry]; linarith [h₂.2],
        h₂.2.trans (le_mul_of_one_le_left hd₀.le ha₁), by
        rw [mul_assoc, show T = (2:ℝ)^r.den.factorization 2 by rfl, h₃]
        exact mul_le_mul_of_nonneg_right h₁.1 hd₀.le⟩
    · exact ⟨by dsimp [T, valuationEntry]; linarith [h₁.2],
        h₁.2.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)), by
        rw [mul_right_comm, show T = (2:ℝ)^r.num.natAbs.factorization 2 by rfl, strip_two _ ha]
        exact mul_le_mul_of_nonneg_left h₂.1 (abs_nonneg _)⟩
  have hs : |x * r.den - r.num| * (r.den:ℝ) * (r.den:ℝ)^δ < T := by
    rw [Rat.cast_def, rpow_add hd₀, rpow_two, sub_div' hd₀.ne', abs_div,
      abs_of_pos hd₀] at he
    change |x * r.den - r.num| / r.den / T < _ at he
    field_simp at he
    linarith
  have hu := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity)
    (one_le_rpow (by linarith : (1:ℝ) ≤ r.den) hδ.le)) hs
  refine ⟨ha, ?_, ?_, ?_⟩
  · rintro rfl
    simp only [zero_mul, zero_sub, abs_neg] at hu
    exact (not_lt_of_ge hb.2.1) hu
  · have ht' := mul_le_mul_of_nonneg_left hd₂ (abs_nonneg (x * (r.den:ℝ) - r.num))
    have hm := abs_sub (x * (r.den:ℝ)) (x * r.den - r.num)
    rw [sub_sub_cancel, abs_mul, abs_of_pos hd₀] at hm
    linarith [hb.1]
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hd₀
    linarith only [hb.2.2, mul_le_mul_of_nonneg_left hs.le
      (show 0 ≤ (outside {2} r.num : ℝ) * outside {2} r.den by positivity)]

end RokickiConstant.ThirdGrid
