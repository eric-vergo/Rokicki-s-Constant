/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionOrderTargets

/-! # Common approximants for every mask at the prescribed pair slots -/

open Filter Topology Real MvPolynomial
namespace RokickiConstant.SparseDeletion

noncomputable def scaleIndex (k : ℕ) := pairSlot k + 1

noncomputable def maskTrunc (k : ℕ) (a : ℕ → Prop) :=
  trunc (switched a) (pairSlot k)

noncomputable def readingPoint (o : Option (ℕ → Prop)) :=
  o.elim (primeReading baseline) maskDiff

noncomputable def readingApprox (k : ℕ) (o : Option (ℕ → Prop)) :=
  o.elim (finiteValue k) (maskTrunc k)

theorem mask_grid : fastGrid maskDiff maskTrunc scaleIndex := by
  refine ⟨fun k a ↦ trunc_grid (switched_bit a) _, fun a D ↦ ?_⟩
  rw [maskDiff, selector_difference]
  exact trunc_fast pairSlot_rapid (switched_bit a) (fun m hm ↦ by simp [switched, hm]) D

theorem point_fast (o) (D : ℕ) :
    Tendsto (fun k ↦ (2 : ℝ) ^ (D * scaleIndex k) *
      (readingApprox k o - readingPoint o)) atTop (𝓝 0) := by
  cases o with
  | none => exact finite_fast D
  | some a => exact mask_grid.2 a D

theorem point_integral (P : MvPolynomial (Option (ℕ → Prop)) ℚ) :
    integralForm rokickiConstant scaleIndex (fun n ↦ aeval (readingApprox n) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact integralForm.rat _ _ a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    cases i with
    | none => exact hp.mul_baseline
    | some a =>
      exact hp.dyadic_mul (fun n ↦ mask_grid.1 n a)
        (fun n ↦ (trunc_abs (switched_bit a) _).trans (one_le_pow₀ (by norm_num)))

theorem point_vanish (hr : IsAlgebraic ℚ rokickiConstant)
    (P : MvPolynomial (Option (ℕ → Prop)) ℚ) (hp : aeval readingPoint P = 0) :
    ∀ᶠ n in atTop, aeval (readingApprox n) P = 0 := by
  let K := IntermediateField.adjoin ℚ ({rokickiConstant} : Set ℝ)
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ by obtain rfl : x = rokickiConstant := hx; exact hr.isIntegral)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℝ := K.subtype
  let z : K := ⟨rokickiConstant, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  refine controlled_transfer (σ := σ) ?_ point_fast P hp
  rintro (_ | a)
  · exact controlled.affine σ z (fun n ↦ Nat.succ_le_succ (pairSlot_rapid.1.id_le n))
      rokickiConstant_mem_Icc (fun n ↦ binaryTail_mem_Icc (finite_bit n) 0) finite_grid
  · exact controlled.dyadic σ (fun n ↦ mask_grid.1 n a)
      (fun n ↦ (trunc_abs (switched_bit a) _).trans (one_le_pow₀ (by norm_num)))

end RokickiConstant.SparseDeletion
