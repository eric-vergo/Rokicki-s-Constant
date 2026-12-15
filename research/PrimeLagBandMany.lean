/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTensor
import research.PrimeLagBandEvent
import research.PrimeLagBandVisible

/-! # Cancellation survives summation of the visible label costs -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem inject_three {x t z : ℕ} (h : x ≠ t ∧ z ≠ x ∧ z ≠ t) :
    Function.Injective ![x,t,z] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h.1,h.1.symm,h.2.1,h.2.1.symm,h.2.2,h.2.2.symm]

private theorem inject_four {x t z v : ℕ} (h : x ≠ t ∧ z ≠ v ∧ separate x t z v) :
    Function.Injective ![x,t,z,v] := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₁.symm,h₂,h₂.symm,h₃,h₃.symm,
    h₄,h₄.symm,h₅,h₅.symm,h₆,h₆.symm]

theorem many_anchor :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y H : ℕ, 2 ≤ y → 2 ≤ H →
      |threeOffsets (Ioc 0 H) (fun x t z ↦ signedAnchor y x x t z)| ≤
        C * (log y) * (8 * (H:ℝ)^2) * (log H)^k ∧
      |fourOffsets (Ioc 0 H) (signedAnchor y)| ≤ C * (136 * (H:ℝ)^2) * (log H)^k := by
  obtain ⟨C,hC,k,h⟩ := jointHeightLaw_proof
  refine ⟨C,hC,k,fun y H hy hH ↦ ?_⟩
  let J := Ioc 0 H
  obtain ⟨h₄,h₃⟩ := eventLaw_proof (allPrimes y) all_prime H
  constructor
  · let σ : Fin 4 → Fin 3 := ![0,0,1,2]
    have hσ : Function.Surjective σ := by
      intro i
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
      exact ⟨3,rfl⟩
    let a (i : ℕ × ℕ × ℕ) := ![i.1,i.2.1,i.2.2]
    let w (i : ℕ × ℕ × ℕ) :=
      if i.1 ≠ i.2.1 ∧ i.2.2 ≠ i.1 ∧ i.2.2 ≠ i.2.1 then
        turnRe i.1 ^ 2 * turnRe i.2.1 * turnRe i.2.2 else 0
    have ha (i) (hi : i ∈ J ×ˢ J ×ˢ J) (hw : w i ≠ 0) :
        Function.Injective (a i) ∧ ∀ j, a i j ∈ J := by
      simp only [mem_product] at hi; obtain ⟨hx,ht,hz⟩ := hi
      unfold w at hw
      split at hw
      next hh =>
        refine ⟨inject_three hh,fun j ↦ ?_⟩
        fin_cases j <;> first | exact hx | exact ht | exact hz
      contradiction
    have hu (e : ℕ → Label 3) :
        |∑ i ∈ J ×ˢ J ×ˢ J, w i * event (allPrimes y) e (a i)| ≤ 8 * (H:ℝ)^2 := by
      simpa only [eventThree,J,w,a,sum_product,ite_mul,zero_mul] using h₃ e
    have he (x t z : ℕ) : jointMean y id ![x,x,t,z] = jointMean y σ ![x,t,z] :=
      joint_with y (by intro i; fin_cases i <;> rfl)
    have hh := h y hy 3 σ hσ H hH _ (J ×ˢ J ×ˢ J) w a ha _ (by positivity) hu
    simpa only [threeOffsets,J,w,a,sum_product,ite_mul,zero_mul,signedAnchor,he,sq,
      show 4-3 = (1:ℕ) by decide,pow_one] using hh
  let a (i : (ℕ × ℕ) × (ℕ × ℕ)) := ![i.1.1,i.1.2,i.2.1,i.2.2]
  let w (i : (ℕ × ℕ) × (ℕ × ℕ)) := if i.1.1 ≠ i.1.2 ∧ i.2.1 ≠ i.2.2 ∧
      separate i.1.1 i.1.2 i.2.1 i.2.2 then
    turnRe i.1.1 * turnRe i.1.2 * turnRe i.2.1 * turnRe i.2.2 else 0
  have ha (i) (hi : i ∈ (J ×ˢ J) ×ˢ (J ×ˢ J)) (hw : w i ≠ 0) :
      Function.Injective (a i) ∧ ∀ j, a i j ∈ J := by
    simp only [mem_product] at hi
    unfold w at hw
    split at hw
    next hh =>
      refine ⟨inject_four hh,fun j ↦ ?_⟩
      fin_cases j <;> first | exact hi.1.1 | exact hi.1.2 | exact hi.2.1 | exact hi.2.2
    contradiction
  have hu (e : ℕ → Label 4) :
      |∑ i ∈ (J ×ˢ J) ×ˢ (J ×ˢ J), w i * event (allPrimes y) e (a i)| ≤ 136 * (H:ℝ)^2 := by
    simpa only [eventFour,J,w,a,sum_product,ite_mul,zero_mul] using h₄ e
  have hh := h y hy 4 id Function.surjective_id H hH _ _ w a ha _ (by positivity) hu
  simpa only [fourOffsets,J,w,a,sum_product,ite_mul,zero_mul,signedAnchor,Nat.sub_self,
    pow_zero,mul_one] using hh

end RokickiConstant.MarkedMoments.Lag.Band
