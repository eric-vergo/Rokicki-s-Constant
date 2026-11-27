/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionModulusTargets
import RokickiConstant.General.Decoding

/-! # Limiting disagreement of deterministic congruence rules -/

open Filter Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- The actual eligible-prime counts for a deterministic rule have the indicated limit. -/
def attained (v : ℝ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (G : ℕ → Prop), Tendsto (disagreement m G) atTop (𝓝 v)

/-- Rational affine dependence on the original constant, with the sharp slope constraint. -/
def admissibleError (v : ℝ) : Prop :=
  0 < v ∧ v < 1 ∧ ∃ a b : ℚ, |b| ≤ 1 ∧ v = (a : ℝ) + b * rokickiConstant

/-- The complete range as the positive modulus and the deterministic rule vary. -/
def errorSpectrum : Prop := ∀ v : ℝ, attained v ↔ admissibleError v

/-- Resolved cases are deliberately flipped with fraction s; the unresolved class gets yes
with fraction t. The weight of unresolved cases after N signs is 2⁻ᴺ. -/
noncomputable def mixedError (N : ℕ) (s t : ℚ) : ℝ :=
  let w := (1 / 2 : ℝ) ^ N
  let E := binaryTail rokickiDigit N
  (1 - w) * s + w * ((1 - t) * E + t * (1 - E))

def mixedAttainable (v : ℝ) : Prop :=
  ∃ N : ℕ, ∃ s t : ℚ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ mixedError N s t = v

/-- Arithmetic part of the spectrum, separate from implementation by congruence rules. -/
def mixtureRange : Prop := ∀ v : ℝ, mixedAttainable v ↔ admissibleError v

/-- Among eligible classes modulo 24 this rule answers yes on 1, 7 and 17. -/
def quarterRule (c : ℕ) : Prop := c = 1 ∨ c = 7 ∨ c = 17

/-- An exact rational error for the actual prime statistic. -/
def quarterExample : Prop :=
  Tendsto (disagreement 24 quarterRule) atTop (𝓝 (1 / 4 : ℝ))

private theorem tailMixture_mem_Ioo (N : ℕ) {t : ℚ} (ht : t ∈ Set.Icc 0 1) :
    (1 - (t : ℝ)) * binaryTail rokickiDigit N + t * (1 - binaryTail rokickiDigit N) ∈
      Set.Ioo (0 : ℝ) 1 := by
  have he := binaryTail_rokickiDigit_mem_Ioo N
  have hc : 1 - binaryTail rokickiDigit N ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [he.2], by linarith [he.1]⟩
  have ht' : (t : ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  exact (convex_Ioo (0 : ℝ) 1) he hc (sub_nonneg.mpr ht'.2) ht'.1 (by ring)

private theorem mixedError_eq (N : ℕ) (s t : ℚ) :
    mixedError N s t =
      (((1 - (1 / 2 : ℚ) ^ N) * s + (1 / 2 : ℚ) ^ N *
        (t - (1 - 2 * t) * oeisA362583 N) : ℚ) : ℝ) + (1 - 2 * (t : ℝ)) * rokickiConstant := by
  rw [mixedError, ← two_pow_mul_rokickiConstant_sub_oeisA362583]
  push_cast
  rw [one_div_pow]
  field_simp
  ring

/-- The possible affine errors of the two rational decisions fill exactly the stated strip. -/
theorem mixtureRange_proof : mixtureRange := by
  intro v
  constructor
  · rintro ⟨N, s, t, hs, ht, rfl⟩
    have hw : 0 < (1 / 2 : ℝ) ^ N := by positivity
    have hw' : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs' : (s : ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
    have he := tailMixture_mem_Ioo N ht
    have hlo := mul_pos hw he.1
    have hhi := mul_lt_mul_of_pos_left he.2 hw
    have hl := mul_nonneg (sub_nonneg.mpr hw') hs'.1
    have hu := mul_le_mul_of_nonneg_left hs'.2 (sub_nonneg.mpr hw')
    let a := (1 - (1 / 2 : ℚ) ^ N) * s + (1 / 2 : ℚ) ^ N * (t - (1 - 2 * t) * oeisA362583 N)
    refine ⟨?_, ?_, a, 1 - 2 * t, abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    · simpa only [mixedError] using add_pos_of_nonneg_of_pos hl hlo
    · unfold mixedError
      linarith
    · push_cast
      exact mixedError_eq N s t
  · rintro ⟨hv, hv', a, b, hb, heq⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hv (sub_pos.mpr hv')) (by norm_num : (1 / 2 : ℝ) < 1)
    let w := (1 / 2 : ℚ) ^ N
    let t := (1 - b) / 2
    let c := w * (t - b * oeisA362583 N)
    let s := (a - c) / (1 - w)
    have hw : (w : ℝ) = (1 / 2 : ℝ) ^ N := by simp [w]
    have hw₀ : 0 < (w : ℝ) := by rw [hw]; positivity
    have hwv : (w : ℝ) < v := hw ▸ (lt_min_iff.mp hN).1
    have hwv' : (w : ℝ) < 1 - v := hw ▸ (lt_min_iff.mp hN).2
    have hw₁ : 0 < 1 - w := by exact_mod_cast (show 0 < 1 - (w : ℝ) by linarith)
    have ht : t ∈ Set.Icc 0 1 :=
      ⟨by dsimp [t]; linarith [(abs_le.mp hb).2], by dsimp [t]; linarith [(abs_le.mp hb).1]⟩
    have hbt : 1 - 2 * t = b := by dsimp [t]; ring
    have hbt' : 1 - 2 * (t : ℝ) = b := by exact_mod_cast hbt
    have hc : mixedError N 0 t = (c : ℝ) + b * rokickiConstant := by
      rw [mixedError_eq, mul_zero, zero_add, hbt, hbt']
    have hu : 0 < mixedError N 0 t ∧ mixedError N 0 t < (w : ℝ) := by
      have hh := tailMixture_mem_Ioo N ht
      simpa [mixedError, hw] using And.intro (mul_pos hw₀ hh.1) (mul_lt_mul_of_pos_left hh.2 hw₀)
    have hnum : 0 ≤ a - c := by exact_mod_cast (show 0 ≤ (a : ℝ) - c by linarith [hu.2])
    have hden : a - c ≤ 1 - w := by exact_mod_cast (show (a : ℝ) - c ≤ 1 - w by linarith [hu.1])
    refine ⟨N, s, t, ⟨div_nonneg hnum hw₁.le, (div_le_one hw₁).mpr hden⟩, ht, ?_⟩
    rw [mixedError_eq, hbt, hbt', heq]
    congr 2
    change (1 - w) * ((a - c) / (1 - w)) + c = a
    field_simp
    ring

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.mixtureRange_proof
