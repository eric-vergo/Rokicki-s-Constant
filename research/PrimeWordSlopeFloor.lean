/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeFloorTargets

/-! # Parity and growth of the integral corner count -/

namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem cornerCount_mul (s : ℕ) :
    cornerCount s = (s/2 + 1) * ((s+1)/2) := by
  let u := s/2
  have h : s = 2*u ∨ s = 2*u+1 := by unfold u; omega
  unfold cornerCount
  rcases h with h|h
  · have e : (s+1)^2 = 4*((u+1)*u)+1 := by rw [h]; nlinarith
    rw [e,show (s+1)/2 = u by omega]
    change _ = (u+1)*u
    omega
  · have e : (s+1)^2 = 4*((u+1)*(u+1)) := by rw [h]; nlinarith
    rw [e,show (s+1)/2 = u+1 by omega]
    change _ = (u+1)*(u+1)
    omega

theorem cornerCount_area (s : ℕ) :
    let u := s/2
    let v := s-u
    u*(u+1)+v*(v+1) = 2*cornerCount s := by
  intro u v
  rw [cornerCount_mul,show (s+1)/2 = v by unfold v u; omega]
  change _ = 2*((u+1)*v)
  rcases (show v = u ∨ v = u+1 by unfold v u; omega) with h|h <;> rw [h] <;> nlinarith

theorem floorSlopeStep {m n s : ℕ} (hm : 2 ≤ m) (h : n ≤ m*cornerCount s) :
    n+2 ≤ m*cornerCount (s+1) := by
  have h₁ : cornerCount s + 1 ≤ cornerCount (s+1) := by
    by_cases hs : s = 0
    · subst s; decide
    unfold cornerCount
    have : (s+1)^2+4 ≤ (s+1+1)^2 := by nlinarith [show 1 ≤ s by omega]
    omega
  have h₂ := Nat.mul_le_mul_left m h₁
  rw [Nat.mul_add,Nat.mul_one] at h₂
  omega

theorem floorSlopeExtend {m n s t : ℕ} (hm : 2 ≤ m)
    (h : n+s ≤ m*cornerCount s) (ht : s ≤ t) : n+t ≤ m*cornerCount t := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    have := floorSlopeStep hm ih
    omega

theorem cornerCount_relax {m n t : ℕ} (h : n ≤ m*cornerCount t) :
    4*n ≤ m*(t+1)^2 := by
  have hu : 4*cornerCount t ≤ (t+1)^2 := by unfold cornerCount; omega
  exact (Nat.mul_le_mul_left 4 h).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left m hu)

end RokickiConstant.MarkedMoments.Lag.Words.Loops
