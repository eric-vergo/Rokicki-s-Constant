/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapStageInput

/-! # A fixed bound on all gaps limits the length of a prime chain -/

open Filter Finset
namespace RokickiConstant.GapModel
open ErdosMultiscale

theorem chain_span {B n k : ℕ} (hg : ∀ i ∈ Ico n (n+k), step primes i ≤ B) :
    primes (n+k) ≤ primes n + B*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun i hi ↦ hg i (mem_Ico.mpr (by have := mem_Ico.mp hi; omega)))
    have hu := hg (n+k) (mem_Ico.mpr (by omega))
    rw [step] at hu
    rw [← Nat.add_assoc, Nat.mul_succ]
    omega

theorem boundedChainLaw_proof : boundedChainLaw := by
  intro B
  obtain ⟨P, _, hp, hd⟩ := exists_dilute (B+1) 0
  have hK := Nat.totient_pos.mpr hp
  refine ⟨P.totient, hK, ?_⟩
  filter_upwards [primes_mono.tendsto_atTop.eventually (eventually_gt_atTop P)] with n hn
  by_contra! h
  have hl : B * P.totient < P := by
    rw [mul_assoc, add_mul, one_mul] at hd
    omega
  have hh : primes (n + P.totient) < primes n + P :=
    (chain_span h).trans_lt (Nat.add_lt_add_left hl _)
  have hu := slot_add_one_le_totient (P := P) (c := primes n) (n := n+P.totient)
    (primes_mono.monotone (Nat.le_add_right ..)) hh hn
  have hc : Nat.count Nat.Prime (primes n) = n :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  omega

end RokickiConstant.GapModel
