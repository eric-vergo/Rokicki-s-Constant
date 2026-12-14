/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionMaskPoints
import research.DeletionSpecialization
import research.DeletionSharpExponent

/-! # The baseline degree bounds the order of exceptional approximation -/

open Filter Topology Real Finset MvPolynomial
namespace RokickiConstant.SparseDeletion

theorem affine_grid_rat (k : ℕ) :
    ∃ r : ℚ, finiteValue k = 2^(k+1) * rokickiConstant + r := by
  obtain ⟨u, hu⟩ := finite_grid k
  refine ⟨u / 2^(pairSlot k + 1), ?_⟩
  push_cast
  rw [← hu, mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem mask_eval_rat (P : MvPolynomial (ℕ → Prop) ℚ) (n : ℕ) :
    ∃ q : ℚ, aeval (maskTrunc n) P = q := by
  obtain ⟨b, hb, D, he⟩ := clear_grid mask_grid P
  obtain ⟨u, hu⟩ := he n
  refine ⟨u / (b * 2^(D * scaleIndex n)), ?_⟩
  push_cast
  rw [← hu, mul_div_cancel_left₀ _ (by positivity)]

theorem orderCriterion_proof : orderCriterion := by
  intro d p hd hp
  let F : MvPolynomial (Option (ℕ → Prop)) ℚ :=
    ∑ i ∈ range (d+1), rename some (p i) * X none ^ i
  have hf : aeval readingPoint F = 0 := by
    simp only [F, map_sum, map_mul, map_pow, aeval_rename, aeval_X]
    exact hp
  have hs : ∀ᶠ k in atTop, ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
      Polynomial.aeval rokickiConstant Q ≠ 0 ∧
      Polynomial.aeval rokickiConstant Q = aeval (readingApprox k) F := by
    have hb : Tendsto finiteValue atTop (𝓝 (primeReading baseline)) := by
      simpa using (finite_fast 0).add_const (primeReading baseline)
    simp only [F, map_sum, map_mul, map_pow, aeval_rename, aeval_X]
    exact affine_specialization irrational_rokickiConstant'
      (c := fun k i ↦ aeval (maskTrunc k) (p i)) (v := fun i ↦ aeval maskDiff (p i))
      (fun i ↦ eval_limit mask_grid.limit (p i)) hd hb affine_grid_rat
      (fun k i ↦ mask_eval_rat (p i) k)
  have ht : Transcendental ℚ rokickiConstant := by
    intro h
    obtain ⟨k, ⟨Q, _, hn, he⟩, hz⟩ := (hs.and (point_vanish h F hf)).exists
    exact hn (he.trans hz)
  refine ⟨ht, (point_integral F).infiniteAt_of_specialization ht hs fun D ↦ ?_⟩
  simpa only [hf, sub_zero] using fast_eval point_fast D F

end RokickiConstant.SparseDeletion
