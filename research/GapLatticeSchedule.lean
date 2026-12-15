/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeWidth

/-! # A monotone digit budget covering an expensive first retry -/

namespace RokickiConstant.GapModel
namespace Box.Lattice

structure Schedule {b c : ℕ} (A : Bases b c) (M N : ℕ) where
  R : Route A.factor M N

namespace Schedule
variable {b c M N : ℕ} {A : Bases b c} (S : Schedule A M N)

noncomputable def stop (i : ℕ) :=
  if 3*S.R.W.cap (A.target i) < step primes (A.target i) then A.target i else i

lemma stops (i : ℕ) : i ≤ S.stop i ∧ S.stop i ≤ A.target i := by
  have := A.target_ge i
  unfold stop
  split <;> omega

noncomputable def edge : ℕ → ℕ
  | 0 => S.R.W.cut 0
  | j+1 => S.stop (edge j) + 1

lemma rising : StrictMono S.edge := strictMono_nat_of_lt_succ fun j ↦ by
  conv_rhs => rw [edge]
  exact Nat.lt_succ_of_le (S.stops _).1

lemma late (j : ℕ) : S.R.W.cut 0 ≤ S.edge j := S.rising.monotone (Nat.zero_le _)

noncomputable def last (j : ℕ) := S.stop (S.edge j)

lemma ends (j : ℕ) : S.edge (j+1) = S.last j + 1 := rfl

lemma last_mono : StrictMono S.last := by
  intro j k h
  have := S.rising (Nat.succ_lt_succ h)
  rw [S.ends,S.ends] at this
  omega

lemma last_late (j : ℕ) : S.R.W.cut 0 ≤ S.last j :=
  (S.late j).trans (S.stops _).1

def lengthAt (e : ℕ → ℕ) (j : ℕ) := e (j+1) - e j

lemma admissible (j : ℕ) : A.valid (lengthAt S.edge j) := by
  rw [lengthAt,S.ends,last,stop]
  split
  · rw [Bases.target,Nat.sub_add_cancel (by have := A.span_pos (S.edge j); omega),
      Nat.add_sub_cancel_left]
    exact A.admissible _
  exact ⟨0,by simp⟩

noncomputable def allowance (i : ℕ) := S.R.unit i * (b*c)^A.span i

lemma allowance_mono : Monotone S.allowance := by
  intro i j h
  exact Nat.mul_le_mul (Nat.le_of_dvd (S.R.unit_pos j) (S.R.unit_dvd h))
    (Nat.pow_le_pow_right (by have := A.big; omega) (A.span_mono h))

lemma allowance_le (i : ℕ) : S.allowance i ≤ S.R.W.cap i := by
  have he : (S.R.W.active i).L = criticalWidth := (S.R.W.stage _).width
  unfold LiftWheel.cap LiftPlan.cap
  rw [he]
  refine le_trans ?_ (Nat.le_add_left ..)
  rw [S.R.unit_eq,Nat.mul_comm A.factor (S.R.unit _),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (A.span_pow _)

lemma length_le (j : ℕ) : lengthAt S.edge j ≤ A.span (S.last j) := by
  have hu : S.edge j ≤ S.last j ∧ S.last j ≤ A.target (S.edge j) := S.stops _
  refine le_trans ?_ (A.span_mono hu.1)
  rw [lengthAt,S.ends]
  have := A.span_pos (S.edge j)
  unfold Bases.target at hu
  omega

lemma prior_le (j : ℕ) : prior S.edge j ≤ A.span (S.last j) := by
  cases j with
  | zero => exact A.span_pos _
  | succ j =>
    rw [prior,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    exact (S.length_le j).trans (A.span_mono (S.last_mono j.lt_succ_self).le)

lemma capacity (j : ℕ) :
    S.R.unit (S.last j)*A.period (prior S.edge j) (lengthAt S.edge j) ≤ S.allowance (S.last j) :=
  Nat.mul_le_mul_left _ (A.period_le (S.prior_le j) (S.length_le j))

noncomputable def scheme : Scheme A where
  edge := S.edge
  mono := S.rising
  amp j := S.R.unit (S.last j)
  pos _ := S.R.unit_pos _
  chain j := S.R.unit_dvd (S.last_mono j.lt_succ_self).le
  valid := S.admissible
  budget := by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) ?_
      (ErdosPrimeSeries.summable_primeSeries.comp_injective S.last_mono.injective)
    intro j
    rw [S.ends]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (((S.capacity j).trans
      (S.allowance_le _)).trans
      ((S.R.W.active _).cap_le (S.R.W.above_cut (S.last_late j))))) (by positivity)

end Schedule
end Box.Lattice

end RokickiConstant.GapModel
