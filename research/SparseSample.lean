/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SparseSampleTargets
import research.SparseDeletion
import Mathlib.NumberTheory.Real.Irrational

/-! # Normality of sparse prime samples -/

open MeasureTheory
namespace RokickiConstant.SparseDeletion

private theorem irrational_tail {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (hx : Irrational (binaryTail d 0)) (n : ℕ) : Irrational (binaryTail d n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [binaryTail_succ hd, irrational_sub_natCast_iff]
    simpa using (irrational_natCast_mul_iff (n := 2)).mpr ⟨by decide, ih⟩

theorem sample_normal {x : ℝ} (h : primeSample x) (hx : Irrational x) :
    x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2 := by
  obtain ⟨s, hs, rfl⟩ := h
  have hd (k : ℕ) : (Real.rokickiDigit ∘ s) k ≤ 1 := Real.rokickiDigit_le_one _
  have ht (k : ℕ) : binaryTail (Real.rokickiDigit ∘ s) k < 1 :=
    (binaryTail_mem_Icc hd k).2.lt_of_ne (irrational_tail hd hx k).ne_one
  rw [Real.isNormal_rokickiConstant_iff_isNormalSeq, ← normal_iff hs, binaryTail_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨Real.rokickiDigit ∘ s, fun k ↦ Nat.lt_succ_of_le (hd k),
    by simp, h⟩⟩
  exact (isUniformlyDistributedModOne_two_pow_mul_tsum_iff hd ht).mp
    h.isUniformlyDistributedModOne_two_pow_mul

/-- This conclusion concerns random samples. It makes no transcendence assertion
for any fixed exponent. -/
theorem sampleLaw_proof : sampleLaw := by
  intro μ _ hμ hs
  filter_upwards [hs, (Algebraic.countable ℚ ℝ).ae_notMem μ] with x h hx
  have ht : Transcendental ℚ x := hx
  exact ⟨ht, sample_normal h ht.irrational⟩

end RokickiConstant.SparseDeletion
