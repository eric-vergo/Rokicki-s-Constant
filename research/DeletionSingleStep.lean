/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionDerivative

/-! # Detecting a relation in one additional coordinate -/

open Filter Topology MvPolynomial
namespace RokickiConstant.SparseDeletion

theorem independent_extra {ι : Type} {x : Option ι → ℝ} {y : ℕ → Option ι → ℝ}
    (hx : AlgebraicIndependent ℚ (fun i ↦ x (some i)))
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)))
    (hm : ∀ S : Set ι, S.Finite → ∃ᶠ n in atTop,
      y (n + 1) none ≠ y n none ∧ ∀ i ∈ S, y (n + 1) (some i) = y n (some i))
    (hv : ∀ P : MvPolynomial (Option ι) ℚ, aeval x P = 0 →
      ∀ᶠ n in atTop, aeval (y n) P = 0) :
    AlgebraicIndependent ℚ x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  induction P using WellFounded.induction (measure totalDegree).wf with
  | h P ih =>
    have hd : pderiv none P = 0 := by
      rcases Nat.eq_zero_or_pos P.totalDegree with h | h
      · rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]
      apply ih _ (degree_step none h)
      let z := fun n i ↦ if i = none ∨ i ∈ P.vars then y n i else x i
      have hz (i) : Tendsto (fun n ↦ z n i) atTop (𝓝 (x i)) := by
        unfold z
        by_cases hi : i = none ∨ i ∈ P.vars
        · simpa [hi] using hy i
        · simp [hi]
      refine pderiv_vanish hz none ?_ ?_
      · refine (hm (some ⁻¹' (P.vars : Set (Option ι)))
          (P.vars.finite_toSet.preimage (Option.some_injective _).injOn)).mono fun n hn ↦ ?_
        refine ⟨by simpa [z] using hn.1, ?_⟩
        rintro (_ | i) hi
        · exact (hi rfl).elim
        by_cases h : some i ∈ P.vars
        · simpa [z, h] using hn.2 i h
        · simp [z, h]
      · filter_upwards [hv P hP] with n hn
        rw [← hn]
        exact eval₂Hom_congr' (f₁ := algebraMap ℚ ℝ) (g₁ := z n) (g₂ := y n) (p₁ := P)
          rfl (fun i hi _ ↦ ite_eq_left (.inr hi)) rfl
    have hs : (P.vars : Set (Option ι)) ⊆ Set.range some := by
      rintro (_ | i) hi
      · obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support none).mp hi
        have he := coeff_pderiv (i := none) P (m - Finsupp.single none 1)
        rw [hd, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)] at he
        simp [mem_support_iff.mp hm, show ∀ a : ℕ, (a : ℚ) + 1 ≠ 0 from fun _ ↦ by positivity] at he
      · exact ⟨i, rfl⟩
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P some (Option.some_injective _) hs
    rw [aeval_rename] at hP
    rw [hx.eq_zero_of_aeval_eq_zero Q hP, map_zero]

end RokickiConstant.SparseDeletion
