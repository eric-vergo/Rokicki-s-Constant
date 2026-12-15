/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheelTargets

/-! # Joining critical plans at block boundaries -/

open Filter Real
namespace RokickiConstant.GapModel

/-- A block can always finish with untouched baseline at the next index.
Otherwise every sufficiently late attempt falls back to a singleton, forcing
all sufficiently late prime gaps to be bounded. -/
theorem LiftPlan.seam {M N : ℕ} (P : LiftPlan M N) (T : ℕ) :
    ∃ j, T ≤ P.edge j ∧ P.z (P.edge j) = primes (P.edge j) := by
  by_contra! h
  have he (n : ℕ) (hn : P.edge T ≤ n) : ∃ j, P.edge j = n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨_,rfl⟩
    | succ n hn ih =>
      obtain ⟨j,rfl⟩ := ih
      have hh := h (j+1) ((P.rising.id_le _).trans (hn.trans (P.rising.monotone (Nat.le_succ j))))
      have hstop : P.stop (P.edge j) = P.edge j := by
        unfold stop
        split
        · rename_i hg
          have ha : P.endpoint j = P.aim (P.edge j) := ite_eq_left hg
          rw [P.ends,ha] at hh
          exact (hg.not_ge ((P.sparse _ hh).trans (Nat.le_add_right ..))).elim
        rfl
      exact ⟨j+1,congrArg (· + 1) hstop⟩
  obtain ⟨k,_,hk⟩ := boundedChainLaw_proof P.B
  obtain ⟨n,hn,i,hi,hg⟩ := ((eventually_ge_atTop (P.edge T)).and hk).exists
  have hi' := hn.trans (Finset.mem_Ico.mp hi).1
  obtain ⟨j,hj⟩ := he (i+1) (hi'.trans (Nat.le_succ _))
  have hh := h j (by rw [hj]; exact (P.rising.id_le T).trans (hi'.trans (Nat.le_succ _)))
  rw [hj] at hh
  exact hg.not_ge (P.sparse i hh)

def wheelMod (M j : ℕ) := M * (j+1).factorial

structure LiftStage (M N j : ℕ) where
  plan : LiftPlan (wheelMod M j) N
  width : plan.L = criticalWidth
  budget : ∀ i ≥ plan.A, (plan.cap i:ℝ)*log (log i) ≤ 1/(j+1:ℝ)*log i

namespace LiftStage
variable {M N j : ℕ}

/-- Starting a plan later is harmless because the baseline may drop to the
actual prime at the initial position. -/
theorem available (M N j : ℕ) (hm : 0 < M) :
    ∀ᶠ a : ℕ in atTop, ∃ S : LiftStage M N j, S.plan.A = a := by
  have hp : 0 < wheelMod M j := Nat.mul_pos hm (Nat.factorial_pos _)
  obtain ⟨P,hL⟩ := critical_plan (wheelMod M j) N hp
  obtain ⟨b,hb⟩ := eventually_atTop.mp (critical_budget P.B (wheelMod M j)
    (1/(j+1:ℝ)) (by positivity))
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop P.A] with a ha ha'
  let z i := if i ≤ a then primes i else P.z i
  have hle (i) : z i ≤ P.z i := by unfold z; split; exact (P.near i).1; exact le_rfl
  refine ⟨⟨⟨hp,a,P.B,P.late.trans ha',P.start.trans ha',z,?_,?_,?_,?_,P.L,P.mono,
    P.width,fun i hi ↦ P.size i (ha'.trans hi)⟩,hL,?_⟩,rfl⟩
  · intro i hi; exact ite_eq_left hi
  · intro i; unfold z; split
    · exact ⟨le_rfl,Nat.le_add_right ..,.refl _⟩
    exact P.near i
  · intro i hi
    exact (Nat.add_le_add_right (hle _) _).trans ((P.room i (ha'.trans hi)).trans
      (by unfold z; rw [ite_eq_right (by omega)]))
  · intro i h
    unfold z at h; split at h
    · contradiction
    exact P.sparse i h
  · intro i hi
    change ((P.B + wheelMod M j*2^(P.L i):ℕ):ℝ)*_ ≤ _
    rw [hL]
    exact hb i (ha.trans hi)

def joins (S : LiftStage M N j) (T : LiftStage M N (j+1)) : Prop :=
  S.plan.A < T.plan.A ∧ S.plan.z T.plan.A = primes T.plan.A ∧
    ∃ k, S.plan.edge k = T.plan.A

theorem extend (hm : 0 < M) (S : LiftStage M N j) :
    ∃ T : LiftStage M N (j+1), S.joins T := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (available M N (j+1) hm)
  obtain ⟨k,hk,hz⟩ := S.plan.seam (max a (S.plan.A+1))
  obtain ⟨T,ht⟩ := ha _ (le_trans (le_max_left ..) hk)
  exact ⟨T,by rw [ht]; omega,by rwa [ht],k,ht.symm⟩

end LiftStage

structure LiftWheel (M N : ℕ) where
  stage : ∀ j, LiftStage M N j
  joins : ∀ j, (stage j).joins (stage (j+1))

theorem wheel_exists (M N : ℕ) (hm : 0 < M) : Nonempty (LiftWheel M N) := by
  obtain ⟨_,S,_⟩ := (LiftStage.available M N 0 hm).exists
  let f := Nat.rec (motive := fun j ↦ LiftStage M N j) S
    (fun _ s ↦ (s.extend hm).choose)
  exact ⟨f,fun j ↦ ((f j).extend hm).choose_spec⟩

end RokickiConstant.GapModel
