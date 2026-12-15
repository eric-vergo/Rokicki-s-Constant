/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingPhaseTargets

/-! # A slowly growing explicit period containing every fixed divisor eventually -/

open Filter
namespace RokickiConstant.GapCarry

private theorem factorial_slow {k : ℕ} (hk : 8 ≤ k) : k.factorial^3 ≤ 2^(2^k) := by
  have hx : 3*k^2 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  have ht : k ≤ 2^k := (Nat.lt_pow_self (by decide : 1 < 2)).le
  calc
    k.factorial^3 ≤ ((2^k)^k)^3 :=
      Nat.pow_le_pow_left (k.factorial_le_pow.trans (Nat.pow_le_pow_left ht _)) _
    _ = 2^(3*k^2) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) hx

theorem collisionPeriodLaw_proof : collisionPeriodLaw := by
  have hp (t : ℕ) : ∀ᶠ N in atTop, t ≤ Nat.log 2 (Nat.log 2 N) := by
    filter_upwards [eventually_ge_atTop (2^(2^t))] with N hn
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hn)
  refine ⟨fun N ↦ Nat.factorial_pos _,?_,?_⟩
  · filter_upwards [hp 8,eventually_ge_atTop 2] with N hN hn
    have hl := Nat.log_pos_iff.mpr ⟨hn,by decide⟩
    exact (factorial_slow hN).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_log_le_self 2 hl.ne')).trans (Nat.pow_log_le_self 2 (by omega)))
  · intro t ht
    exact (hp t).mono fun _ h ↦ Nat.dvd_factorial ht h

end RokickiConstant.GapCarry
