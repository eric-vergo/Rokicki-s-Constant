/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasOptimalTargets

/-! # A matching lower precision bound from flipping the last requested bit -/

open Real

namespace RokickiConstant.CrossBase

private theorem read_sub_of_single {b m : ℕ} (hb : 2 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (he : ∀ j, j ≠ m → f j = g j) :
    expansionTail b f 0 - expansionTail b g 0 = ((f m : ℝ)-g m)/b^(m+1) := by
  have hsf := summable_expansionTail hb (fun j ↦ (hf j).trans_lt (by omega : 1 < b)) 0
  have hsg := summable_expansionTail hb (fun j ↦ (hg j).trans_lt (by omega : 1 < b)) 0
  unfold expansionTail
  rw [← hsf.tsum_sub hsg, tsum_eq_single m]
  · simp [sub_div]
  · intro j hj
    simp [he j hj]

/-- Changing one bit changes the bias by its exact linear coefficient. At index zero
the coefficient vanishes. At subsequent indices it is positive for radices at least three. -/
theorem streamBias_sub_of_single {b m : ℕ} (hb : 2 ≤ b) {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (he : ∀ j, j ≠ m → f j = g j) :
    streamBias b f - streamBias b g = 2*((b:ℝ)-1)/(b-2:ℝ) * ((f m:ℝ)-g m) *
      (1/2^(m+1) - (b:ℝ)/2 / b^(m+1)) := by
  have h₁ := read_sub_of_single (by decide : 2 ≤ 2) hf hg he
  have h₂ := read_sub_of_single hb hf hg he
  change binaryTail f 0 - binaryTail g 0 = ((f m:ℝ)-g m)/2^(m+1) at h₁
  unfold streamBias
  linear_combination (2*((b:ℝ)-1)/(b-2:ℝ))*h₁ -
    (2*((b:ℝ)-1)/(b-2:ℝ))*((b:ℝ)/2)*h₂

/-- For each N greater than any fixed seed length, flipping the Nth bit produces
a wrong N-bit prefix within four times the binary place value. -/
theorem not_biasIsolates_four_mul {b S N : ℕ} (hb : 3 ≤ b) (hN : S < N) :
    ¬ biasIsolates b S N (4*(1/2 : ℝ)^N) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let f j := if j = m then 1 - rokickiDigit m else rokickiDigit j
  have hf (j) : f j ≤ 1 := by dsimp [f]; split <;> have := rokickiDigit_le_one j <;> omega
  have he (j) (hj : j ≠ m) : f j = rokickiDigit j := by simp [f,hj]
  have hd := streamBias_sub_of_single (by omega : 2 ≤ b) hf rokickiDigit_le_one he
  have hactual : streamBias b rokickiDigit = distinctFailureBias b := by
    simp only [streamBias, distinctFailureBias, binaryTail_zero, expansionTail_zero,
      rokickiConstant, rokickiConstantBase]
  rw [hactual] at hd
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : 0 < (b:ℝ) := by linarith
  have hp : (2:ℝ)^m ≤ (b:ℝ)^m := by gcongr; linarith
  have hle : (b:ℝ)/2 / b^(m+1) ≤ 1/2^(m+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hp hb₀.le]
  have hsub : |1/2^(m+1) - (b:ℝ)/2 / b^(m+1)| ≤ 1/2^(m+1) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_self _ (by positivity)
  have hdigit : |(f m:ℝ)-rokickiDigit m| ≤ 1 := by
    have h₁ : (f m:ℝ) ≤ 1 := by exact_mod_cast hf m
    have h₂ : (rokickiDigit m:ℝ) ≤ 1 := by exact_mod_cast rokickiDigit_le_one m
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (f m)],
      by linarith [Nat.cast_nonneg (α := ℝ) (rokickiDigit m)]⟩
  have hc : |2*((b:ℝ)-1)/(b-2)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)),
      div_le_iff₀ (by linarith)]
    linarith
  have hdiff : |streamBias b f - distinctFailureBias b| ≤ 4*(1/2 : ℝ)^(m+1) := by
    rw [hd, abs_mul, abs_mul, one_div_pow]
    exact (mul_le_mul (mul_le_mul hc hdigit (abs_nonneg _) (by norm_num)) hsub
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  intro h
  have hh := h f hf (fun j hj ↦ he j (by omega)) hdiff m (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one m) with hz | hz <;>
    simp [f,hz] at hh

end RokickiConstant.CrossBase
