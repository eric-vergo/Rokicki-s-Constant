/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVariancePair
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite second moments for centered prime tests -/

open Finset
namespace RokickiConstant.PrimeClass

private theorem expand_test (w : ℕ → ℝ) (S : Finset ℕ) (H Z : ℕ) :
    ∑ x ∈ range Z, test w S H x ^ 2 =
      ∑ ℓ ∈ S, ∑ m ∈ S, ∑ x ∈ range Z, singleTest w ℓ H x * singleTest w m H x := by
  have he (x : ℕ) : test w S H x = ∑ ℓ ∈ S, singleTest w ℓ H x := by
    simp only [test,singleTest,mul_sum]
    exact sum_comm
  simp only [he,sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- The finite estimate does not need a zero mean for the periodic weight. -/
theorem variance_upper {q R H : ℕ} {S : Finset ℕ} {w : ℕ → ℝ}
    (hq : 0 < q) (hs : ∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ H < ℓ ∧ ℓ ≤ R)
    (hw : Function.Periodic w q) (h : ∀ t, |w t| ≤ 1) (Z : ℕ) :
    ∑ x ∈ range Z, test w S H x ^ 2 ≤ Z * (H:ℝ) * mass S + 2 * (q:ℝ) * R^4 * H^2 := by
  have hc : S.card ≤ R := by
    have he : S ⊆ Icc 1 R := fun _ hx ↦ mem_Icc.mpr ⟨(hs _ hx).1.pos,(hs _ hx).2.2.2⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card he
  rw [expand_test]
  refine (sum_le_sum (s := S) (fun ℓ hl ↦ sum_le_sum (s := S)
    (fun m hm ↦ pair_upper hq (hs ℓ hl) (hs m hm) hw h Z))).trans ?_
  have hd (ℓ : ℕ) (hl : ℓ ∈ S) :
      ∑ m ∈ S, (if ℓ = m then (Z:ℝ)*H*(1/ℓ) else 0) = (Z:ℝ)*H*(1/ℓ) := by
    rw [sum_ite_eq, if_pos hl]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl hd, mass, mul_sum]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (R:ℝ) * (R * (2 * q * R^2 * H^2)) := by gcongr
    _ = _ := by ring

theorem varianceLaw_proof : varianceLaw := by
  intro q R Z H hq S hs w hw h
  have hm : 0 ≤ mass S := sum_nonneg (fun _ _ ↦ by positivity)
  refine (variance_upper hq hs hw h Z).trans ?_
  have h₁ : 0 ≤ (Z:ℝ) * H * mass S := by positivity
  have h₂ : 0 ≤ (q:ℝ) * R^4 * H^2 := by positivity
  linarith only [h₁,h₂]

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.variance_upper
#print axioms RokickiConstant.PrimeClass.varianceLaw_proof
