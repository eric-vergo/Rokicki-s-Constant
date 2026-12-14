/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPolynomial

/-! # Joint linear independence of all path readings, the baseline and one -/

open MvPolynomial
namespace RokickiConstant.SparseDeletion

theorem independent_with_one {ι : Type} {x : ι → ℝ} (h : AlgebraicIndependent ℚ x) :
    LinearIndependent ℚ (fun i : Option ι ↦ i.elim 1 x) := by
  rw [linearIndependent_option]
  refine ⟨h.linearIndependent, ?_⟩
  change (1 : ℝ) ∉ Submodule.span ℚ (Set.range x)
  intro he
  have hs (a) (ha : a ∈ Submodule.span ℚ (Set.range x)) :
      ∃ P : MvPolynomial ι ℚ, aeval x P = a ∧ constantCoeff P = 0 := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨X i, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp, hu⟩ := ha
      obtain ⟨q, hq, hv⟩ := hb
      exact ⟨p+q, by simp [hp, hq, hu, hv]⟩
    | smul c a _ ha =>
      obtain ⟨p, hp, hu⟩ := ha
      exact ⟨C c * p, by simp [hp, hu, Algebra.smul_def]⟩
  obtain ⟨p, hp, hu⟩ := hs 1 he
  have he : p = 1 := (algebraicIndependent_iff_injective_aeval.mp h) (hp.trans (map_one _).symm)
  simp [he] at hu

theorem deletionLinear_of_polynomial (h : deletionPolynomialLaw) : deletionLinearLaw := by
  let b := primeReading baseline
  let x := fun i ↦ pathReading i - b
  let v := fun o : Option (Option (ℕ → ℕ)) ↦ o.elim b (fun i ↦ i.elim 1 x)
  have hv : LinearIndependent ℚ v := by
    rw [linearIndependent_option]
    refine ⟨independent_with_one pathLaw_proof.2.2.1, ?_⟩
    let A := Algebra.adjoin ℚ (Set.range (fun a ↦ primeReading (selector a) - b))
    have he : Set.range (fun o : Option (ℕ → ℕ) ↦ o.elim 1 x) ⊆ A.toSubmodule := by
      rintro _ ⟨_ | i, rfl⟩
      · exact A.one_mem
      · exact Algebra.subset_adjoin ⟨follows i, rfl⟩
    exact fun hb ↦ h ((Submodule.span_le.mpr he) hb)
  let c : Option (Option (ℕ → ℕ)) → ℚ := fun o ↦ o.elim 0 (fun i ↦ i.elim 0 (fun _ ↦ 1))
  have hh := (linearIndependent_add_smul_iff (v := v) (c := c) (i := none) rfl).mpr hv
  have he : v + (c · • v none) = (fun o : Option (Option (ℕ → ℕ)) ↦
      o.elim b (fun i ↦ i.elim 1 pathReading)) := by
    funext o
    rcases o with _ | (_ | i) <;> simp [v, x, c]
  rw [he] at hh
  exact hh

end RokickiConstant.SparseDeletion
