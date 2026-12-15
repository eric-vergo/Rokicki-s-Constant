/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorSeparate
import research.PrimeLagBandPattern

/-! # Uniform tensor estimate for signed collisions at arbitrary order -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem inj_iff {m : ℕ} (x : Fin m → ℕ) :
    Function.Injective x ↔ ∀ e : Edge m, x e.val.1 ≠ x e.val.2 := by
  refine ⟨fun h e he ↦ e.property.ne (h he),?_⟩
  intro h i j he
  rcases lt_trichotomy i j with h₁|h₁|h₁
  · exact (h ⟨(i,j),h₁⟩ he).elim
  · exact h₁
  exact (h ⟨(j,i),h₁⟩ he.symm).elim

theorem signedEventLaw_proof : signedEventLaw := by
  intro m r H hh t ht hr B hb e
  by_cases hp : ∀ p ∈ B, proper (e p)
  · let A (i : Fin m) (x : ℕ) := x ≡ 0 [MOD pin B e i]
    let q (z : Edge m) := link B e z.val.1 z.val.2
    have ha (i) : Progression (A i) := Progression.modEq (pin_sf hb _ _) _
    have hq (z) : Squarefree (q z) := link_sf hb _ _ _
    have h₁ := separatedLaw_proof _ _ _ hh t ht hr _ ha _ hq univ
    rw [card_univ] at h₁
    refine le_trans ?_ h₁
    apply le_of_eq
    congr 1
    unfold separatedMoment
    refine sum_congr rfl fun x _ ↦ ?_
    have h : (∀ i j, i < j → x i ≡ x j [MOD link B e i j]) ↔
        (∀ z : Edge m, x z.val.1 ≡ x z.val.2 [MOD q z]) :=
      ⟨fun h z ↦ h _ _ z.property,fun h i j hij ↦ h ⟨(i,j),hij⟩⟩
    simp only [event_eq hb,and_iff_right hp,h,inj_iff,mem_univ,true_implies,mul_ite,mul_one,mul_zero,
      ← ite_and,A,and_assoc]
  simp only [event_eq hb,hp,false_and,if_false,mul_zero,sum_const_zero,abs_zero]
  positivity

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.signedEventLaw_proof
