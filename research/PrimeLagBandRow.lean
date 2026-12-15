/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSignTargets

/-! # A squarefree progression with up to two forbidden offsets -/

open Finset Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {A B : ℕ → Prop} {Q : ℕ}

theorem Progression.modEq (h : Squarefree Q) (a : ℕ) :
    Progression (fun x ↦ x ≡ a [MOD Q]) := Or.inr ⟨Q,a,h,fun _ ↦ Iff.rfl⟩

theorem Progression.rev (h : Squarefree Q) (a : ℕ) :
    Progression (fun x ↦ a ≡ x [MOD Q]) :=
  Or.inr ⟨Q,a,h,fun _ ↦ ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩⟩

theorem Progression.and (h : Progression A) (k : Progression B) :
    Progression (fun x ↦ A x ∧ B x) := by
  by_cases he : ∃ c, A c ∧ B c
  · obtain ⟨c,h₁,h₂⟩ := he
    obtain ⟨j,a,hj,ha⟩ := h.resolve_left (fun hn ↦ hn c h₁)
    obtain ⟨k,b,hk,hb⟩ := k.resolve_left (fun hn ↦ hn c h₂)
    refine Or.inr ⟨j.lcm k,c,squarefree_lcm hj hk,fun x ↦ ?_⟩
    dsimp only
    rw [ha,hb]
    exact ⟨fun h ↦ Nat.mod_lcm (h.1.trans ((ha c).mp h₁).symm)
      (h.2.trans ((hb c).mp h₂).symm),
      fun h ↦ ⟨(h.of_dvd (Nat.dvd_lcm_left ..)).trans ((ha c).mp h₁),
        (h.of_dvd (Nat.dvd_lcm_right ..)).trans ((hb c).mp h₂)⟩⟩
  exact Or.inl (not_exists.mp he)

private theorem remove_slot (A : ℕ → Prop) [DecidablePred A] (H u : ℕ) :
    |∑ x ∈ Ioc 0 H, if x ≠ u ∧ A x then turnRe x else 0| ≤
      |∑ x ∈ Ioc 0 H, if A x then turnRe x else 0| + 1 := by
  let f x := if A x then turnRe x else 0
  have he (x : ℕ) : (if x ≠ u ∧ A x then turnRe x else 0) =
      f x - (if x = u then f x else 0) := by
    by_cases h : x = u <;> simp [h,f]
  simp_rw [he]
  rw [sum_sub_distrib,sum_ite_eq']
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  unfold f
  split_ifs <;> first | exact turn_abs_le _ | norm_num

private theorem row_start (H a q : ℕ) (hq : Squarefree q) :
    |∑ x ∈ Ioc 0 H, if x ≡ a [MOD q] then turnRe x else 0| ≤ 6 := by
  let f (x : ℕ) := if x ≡ a [MOD q] then turnRe x else 0
  have hs := progressionTurnLaw_proof a H 1 q squarefree_one hq
  have he (x : ℕ) : (if 1 ∣ x ∧ q ∣ Nat.dist a x then turnRe x else 0) = f x := by
    simp only [one_dvd,true_and,dist_dvd,f]
    exact if_congr ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩ rfl rfl
  simp_rw [he] at hs
  change |∑ x ∈ Ioc 0 H, f x| ≤ 6
  by_cases ha : a ∈ Ioc 0 H
  · rw [← add_sum_erase _ _ ha]
    exact (abs_add_le ..).trans ((add_le_add (show |f a| ≤ 1 from by
      simpa [f,Nat.ModEq.refl] using turn_abs_le a) hs).trans_eq (by norm_num))
  rw [erase_eq_of_notMem ha] at hs
  exact hs.trans (by norm_num)

theorem rowLaw_proof : rowLaw := by
  intro H u v A h
  unfold row
  refine (remove_slot (fun x ↦ x ≠ v ∧ A x) H u).trans
    ((add_le_add (remove_slot A H v) le_rfl).trans ?_)
  rcases h with h|⟨q,a,hq,ha⟩
  · simp [h]; norm_num
  simp_rw [ha]
  linarith only [row_start H a q hq]

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.rowLaw_proof
