/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionMaskField
import research.DeletionRationalTargets

/-! # A rational expression in the mask differences would imply Liouville approximation -/

open Polynomial Real
namespace RokickiConstant.SparseDeletion

theorem infiniteAt.liouville {α : ℝ} (h : infiniteAt α 1) : Liouville α := by
  intro n
  obtain ⟨H, hH, P, hp, hc, hpos, hlt⟩ := h (3*n) 0
  let a := P.coeff 1
  let v := P.coeff 0
  have he : P.eval₂ (Int.castRingHom ℝ) α = (a : ℝ) * α + v := by
    rw [eval₂_eq_sum_range' _ (show P.natDegree < 2 by omega)]
    simp [Finset.sum_range_succ, a, v, add_comm]
  rw [he] at hpos hlt
  have hh : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, zero_mul, zero_add] at hpos hlt
    have hv : v ≠ 0 := fun h ↦ by simp [h] at hpos
    have hu : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv
    exact hlt.not_ge ((one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (show (1 : ℝ) ≤ H by linarith))).trans (by simpa using hu))
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have ho : 1 ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hb : 1 < 2*a^2 := by nlinarith [sq_pos_of_ne_zero ha]
  have hb' : 1 < 2*(a : ℝ)^2 := by exact_mod_cast hb
  have hbnd : 2*(a : ℝ)^2 ≤ (H : ℝ)^3 := by
    have h : |(a : ℝ)| ≤ H := by exact_mod_cast hc 1
    rw [← sq_abs, pow_succ (H : ℝ), mul_comm _ (H : ℝ)]
    gcongr
  have hf : α - (-2*(a : ℝ)*v)/(2*a^2) = (a * α + v) / a := by
    field_simp
    ring
  refine ⟨-2*a*v, 2*a^2, hb, ?_, ?_⟩
  · push_cast
    rw [← sub_ne_zero, hf]
    exact div_ne_zero (abs_pos.mp hpos) ha'
  · push_cast
    rw [hf, abs_div]
    refine (div_le_self hpos.le ho).trans_lt (hlt.trans_le ?_)
    rw [pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hbnd _)

theorem rationalCriterion_proof : rationalCriterion := by
  intro a ha
  have hb : primeReading baseline ∈ maskField := by
    have hd : maskDiff a ∈ maskField := IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩
    simpa [maskDiff] using maskField.sub_mem ha hd
  let b : maskField := ⟨primeReading baseline, hb⟩
  have hv : aeval (primeReading baseline) (X - C b) = 0 := by
    rw [map_sub, aeval_X, aeval_C]
    exact sub_self _
  have h := (maskFieldCriterion_proof _ (X_sub_C_ne_zero b) hv).2
  rw [natDegree_X_sub_C] at h
  exact h.liouville

end RokickiConstant.SparseDeletion
