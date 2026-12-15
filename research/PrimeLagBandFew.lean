/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTensor
import research.PrimeLagBandLoss
import research.PrimeLagBandVisible

/-! # The one- and two-offset terms without any height loss -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
open PrimeTupleSelberg

private theorem visible_one {p x : ℕ} (h : visibleAt ![x] p) : p ∣ x := by
  rcases h with ⟨i,hi⟩|⟨i,j,hij,_⟩
  · fin_cases i; exact hi
  exact (hij (Subsingleton.elim i j)).elim

private theorem visible_two {p x t : ℕ} (h : visibleAt ![x,t] p) :
    p ∣ x*t*Nat.dist x t := by
  rcases h with ⟨i,hi⟩|⟨i,j,hij,he⟩
  · apply dvd_mul_of_dvd_left
    fin_cases i
    · exact dvd_mul_of_dvd_left hi _
    exact dvd_mul_of_dvd_right hi _
  apply dvd_mul_of_dvd_right
  rw [dist_dvd]
  fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | contradiction

theorem one_anchor :
    ∃ C : ℝ, 0 < C ∧ ∀ y H : ℕ, 2 ≤ y →
      |oneOffset (Ioc 0 H) (signedAnchor y)| ≤ C * (H * (log y)^3) := by
  obtain ⟨C,hC,k,h⟩ := jointPointLaw_proof
  obtain ⟨M,hM,hm⟩ := lossMoments_proof k
  refine ⟨C*M,by positivity,fun y H hy ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (hm H)
    (by positivity : 0 ≤ C*(log y)^3)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ (anchor_abs ..).trans ?_
  let σ : Fin 4 → Fin 1 := fun _ ↦ 0
  rw [joint_with (a := ![x]) (σ := σ) y (by intro i; fin_cases i <;> rfl)]
  exact h y hy 1 σ (fun i ↦ ⟨0,Subsingleton.elim _ _⟩) ![x] x (mem_Ioc.mp hx).1
    (fun _ _ ↦ visible_one)

theorem two_anchor :
    ∃ C : ℝ, 0 < C ∧ ∀ y H : ℕ, 2 ≤ y →
      ∀ σ : Fin 4 → Fin 2, Function.Surjective σ →
      ∀ f : ℕ → ℕ → ℝ, (∀ x t, |f x t| ≤ |jointMean y σ ![x,t]|) →
      |twoOffsets (Ioc 0 H) f| ≤ C * ((H:ℝ)^2 * (log y)^2) := by
  obtain ⟨C,hC,k,h⟩ := jointPointLaw_proof
  obtain ⟨M,hM,hm⟩ := two_loss k
  refine ⟨C*M,by positivity,fun y H hy σ hσ f hf ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hm H)
    (by positivity : 0 ≤ C*(log y)^2)).trans_eq (by ring))
  unfold twoOffsets
  simp_rw [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x hx ↦
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht ↦ ?_))
  by_cases hxt : x ≠ t
  · have hx₀ := (mem_Ioc.mp hx).1
    have ht₀ := (mem_Ioc.mp ht).1
    have hd : 0 < Nat.dist x t := by unfold Nat.dist; omega
    rw [if_pos hxt,if_pos hxt]
    exact (hf x t).trans (h y hy 2 σ hσ ![x,t] _ (Nat.mul_pos (Nat.mul_pos hx₀ ht₀) hd)
      (fun _ _ ↦ visible_two))
  simp [hxt]

end RokickiConstant.MarkedMoments.Lag.Band
