/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPackTargets

/-! # A separated congruence slot for each possible group start -/

namespace RokickiConstant.GapModel
open ErdosMultiscale

noncomputable def base (Q n : ℕ) : ℕ := Q * (primes n / Q)
noncomputable def rank (Q n : ℕ) : ℕ := n - Nat.count Nat.Prime (base Q n)

noncomputable def slot (Λ Q n : ℕ) : ℕ :=
  place (base Q n) Q Λ (primes n) (5 * rank Q n) 0

theorem base_bounds {Q : ℕ} (hq : 0 < Q) (n : ℕ) :
    base Q n ≤ primes n ∧ primes n < base Q n + Q := by
  have hm := Nat.mod_add_div (primes n) Q
  have ht := Nat.mod_lt (primes n) hq
  unfold base
  omega

theorem rank_bounds {Q n : ℕ} (hq : 0 < Q) (hn : 2*Q < primes n) :
    rank Q n + 1 ≤ Q.totient ∧ Nat.count Nat.Prime (base Q n) ≤ n := by
  obtain ⟨hl, hu⟩ := base_bounds hq n
  exact slot_add_one_le_totient (n := n) hl hu (by omega)

theorem slot_bounds {Λ Q : ℕ} (hΛ : 0 < Λ) (n : ℕ) :
    base Q n + Q + 10 * Λ * rank Q n ≤ slot Λ Q n ∧
    slot Λ Q n < base Q n + Q + 10 * Λ * rank Q n + Λ := by
  have ht := offset_lt hΛ (base Q n + Q) (primes n)
  unfold slot place
  rw [show Λ * (2 * (5 * rank Q n) + 0) = 10 * Λ * rank Q n by ring]
  omega

theorem slot_upper {Λ Q n : ℕ} (hΛ : 0 < Λ) (hq : 0 < Q) (hn : 2*Q < primes n)
    (hd : 10*Λ*Q.totient ≤ Q) : slot Λ Q n + 5*Λ < base Q n + 2*Q := by
  have hv := (Nat.mul_le_mul_left (10*Λ) (rank_bounds hq hn).1).trans hd
  rw [Nat.mul_succ] at hv
  have hu := (slot_bounds (Q := Q) hΛ n).2
  omega

theorem slot_separated {Λ Q n m : ℕ} (hΛ : 0 < Λ) (hq : 0 < Q) (hn : 2*Q < primes n)
    (hd : 10*Λ*Q.totient ≤ Q) (hm : n < m) : slot Λ Q n + 5*Λ < slot Λ Q m := by
  have h₁ := (slot_bounds (Q := Q) hΛ n).2
  have h₂ := (slot_bounds (Q := Q) hΛ m).1
  have hp : primes n < primes m := Nat.nth_strictMono Nat.infinite_setOfPred_prime hm
  rcases (show primes n / Q ≤ primes m / Q from Nat.div_le_div_right hp.le).eq_or_lt with he|he
  · have he' : base Q n = base Q m := by simp [base, he]
    have hr : rank Q n + 1 ≤ rank Q m := by
      have hu := (rank_bounds hq hn).2
      unfold rank
      rw [← he']
      omega
    have hv := Nat.mul_le_mul_left (10*Λ) hr
    rw [Nat.mul_succ] at hv
    omega
  · have hv := Nat.mul_le_mul_left Q he
    rw [Nat.mul_succ] at hv
    have hb : base Q n + Q ≤ base Q m := hv
    have hu := slot_upper hΛ hq hn hd
    omega

theorem slotLaw_proof : slotLaw := by
  intro Λ hΛ
  obtain ⟨Q, _, hq, hd⟩ := exists_dilute (5*Λ) 0
  rw [show 2*(5*Λ) = 10*Λ by ring] at hd
  refine ⟨Q, slot Λ Q, hq, fun n hn ↦ ?_⟩
  have ht := base_bounds hq n
  have hl := (slot_bounds (Q := Q) hΛ n).1
  have hu := slot_upper hΛ hq hn hd
  exact ⟨by omega, by omega, place_modEq hΛ, fun _ hm ↦ slot_separated hΛ hq hn hd hm⟩

end RokickiConstant.GapModel
