/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandPattern
import research.PrimeLagBandSign

/-! # Cancellation for arbitrary prime labels, including overlapping pair moduli -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem if_equiv {P Q : Prop} {d₁ : Decidable P} {d₂ : Decidable Q}
    {x : ℝ} (h : P ↔ Q) :
    @ite ℝ P d₁ x 0 = @ite ℝ Q d₂ x 0 := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp)]
  rw [if_neg hp,if_neg (mt h.mpr hp)]

private theorem four_links (a : Fin 4 → ℕ) (q : Fin 4 → Fin 4 → ℕ) :
    (∀ i j, i < j → a i ≡ a j [MOD q i j]) ↔
      a 0 ≡ a 1 [MOD q 0 1] ∧ a 2 ≡ a 3 [MOD q 2 3] ∧
      links (q 0 2) (q 0 3) (q 1 2) (q 1 3) (a 0) (a 1) (a 2) (a 3) := by
  constructor
  · exact fun h ↦ ⟨h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),h _ _ (by decide),
      h _ _ (by decide),h _ _ (by decide)⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ i j hij
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ | contradiction

private theorem three_links (a : Fin 3 → ℕ) (q : Fin 3 → Fin 3 → ℕ) :
    (∀ i j, i < j → a i ≡ a j [MOD q i j]) ↔
      a 0 ≡ a 1 [MOD q 0 1] ∧ a 0 ≡ a 2 [MOD q 0 2] ∧ a 1 ≡ a 2 [MOD q 1 2] := by
  constructor
  · exact fun h ↦ ⟨h _ _ (by decide),h _ _ (by decide),h _ _ (by decide)⟩
  rintro ⟨h₁,h₂,h₃⟩ i j hij
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃ | contradiction

private theorem eventFour_bound {B : Finset ℕ} (hb : ∀ p ∈ B, Nat.Prime p)
    (H : ℕ) (e : ℕ → Label 4) :
    |eventFour H B e| ≤ 136 * (H:ℝ)^2 := by
  by_cases hp : ∀ p ∈ B, proper (e p)
  · let A (i : Fin 4) (x : ℕ) := x ≡ 0 [MOD pin B e i]
    have ha (i) : Progression (A i) := .modEq (pin_sf hb e i) 0
    let q := link B e
    have hq (i j) : Squarefree (q i j) := link_sf hb e i j
    refine le_trans ?_ (fourGridLaw_proof H _ _ _ _ (ha 0) (ha 1) (ha 2) (ha 3) _ _ _ _ _ _
      (hq 0 1) (hq 2 3) (hq 0 2) (hq 0 3) (hq 1 2) (hq 1 3))
    apply le_of_eq
    congr 1
    unfold eventFour fourGrid
    dsimp only
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [event_eq hb e,four_links,mul_ite,mul_one,mul_zero,← ite_and]
    refine if_equiv ?_
    have h₀ (v : Fin 4 → ℕ) : (∀ i, v i ≡ 0 [MOD pin B e i]) ↔
        A 0 (v 0) ∧ A 1 (v 1) ∧ A 2 (v 2) ∧ A 3 (v 3) := by
      exact ⟨fun h ↦ ⟨h 0,h 1,h 2,h 3⟩,by
        rintro ⟨h₁,h₂,h₃,h₄⟩ i
        fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄⟩
    simp only [h₀,and_assoc]
    rw [and_iff_right hp]
    rfl
  simp [eventFour,event_eq hb e,hp]

private theorem three_row {B : Finset ℕ} (hb : ∀ p ∈ B, Nat.Prime p)
    (H : ℕ) (e : ℕ → Label 3) (x y : ℕ) :
    |∑ z ∈ Ioc 0 H, if x ≠ y ∧ z ≠ x ∧ z ≠ y then
      turnRe x ^ 2 * turnRe y * turnRe z * event B e ![x,y,z] else 0| ≤ 8 := by
  let F := x ≠ y ∧ (∀ p ∈ B, proper (e p)) ∧ x ≡ 0 [MOD pin B e 0] ∧
    y ≡ 0 [MOD pin B e 1] ∧ x ≡ y [MOD link B e 0 1]
  let P (z : ℕ) := z ≡ 0 [MOD pin B e 2] ∧ x ≡ z [MOD link B e 0 2] ∧
    y ≡ z [MOD link B e 1 2]
  have h₀ (v : Fin 3 → ℕ) : (∀ i, v i ≡ 0 [MOD pin B e i]) ↔
      v 0 ≡ 0 [MOD pin B e 0] ∧ v 1 ≡ 0 [MOD pin B e 1] ∧ v 2 ≡ 0 [MOD pin B e 2] := by
    exact ⟨fun h ↦ ⟨h 0,h 1,h 2⟩,by
      rintro ⟨h₁,h₂,h₃⟩ i
      fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃⟩
  have he (z : ℕ) : (if x ≠ y ∧ z ≠ x ∧ z ≠ y then turnRe x ^ 2 * turnRe y * turnRe z *
        event B e ![x,y,z] else 0) = (if F then turnRe x ^ 2 * turnRe y else 0) *
          (if z ≠ x ∧ z ≠ y ∧ P z then turnRe z else 0) := by
    simp only [event_eq hb e,h₀,three_links,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,← ite_and]
    exact if_congr (by unfold F P; tauto) rfl rfl
  have hp : Progression P := (Progression.modEq (pin_sf hb e 2) 0).and
    ((Progression.rev (link_sf hb e 0 2) x).and (.rev (link_sf hb e 1 2) y))
  simp_rw [he]
  rw [← mul_sum,abs_mul]
  have hb' := rowLaw_proof H x y P hp
  unfold row at hb'
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · split
    · rw [abs_mul,abs_pow]
      exact (mul_le_of_le_one_right (by positivity) (turn_abs_le y)).trans
        (pow_le_one₀ (abs_nonneg _) (turn_abs_le x))
    norm_num
  refine le_trans ?_ hb'
  exact le_of_eq (congrArg abs (sum_congr rfl fun _ _ ↦ if_equiv Iff.rfl))

theorem eventLaw_proof : eventLaw := by
  intro B hb H
  refine ⟨eventFour_bound hb H,fun e ↦ ?_⟩
  unfold eventThree
  dsimp only
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ ((H:ℝ)*8) ?_).trans_eq ?_)
  · intro x _
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (8:ℝ)
      (fun y _ ↦ three_row hb H e x y)).trans_eq ?_)
    simp [nsmul_eq_mul]
  simp only [nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.eventLaw_proof
