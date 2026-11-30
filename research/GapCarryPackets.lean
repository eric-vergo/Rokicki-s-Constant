/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarry
import research.GapTailWitness

/-! # A finite prime-packet test for Erdős problem 251 -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries GapTailWitness

/-- An integer envelope for the remaining genuine gap tail at the prime p. -/
def remainderBound (p : ℕ) : ℕ := 16*((p+4)^2+2*(p+4)+3)

/-- No conditions on primes after the packet enter this upper bound. -/
theorem gapTail_packet_le (t J : ℕ) :
    (2 : ℝ)^J * gapTail t ≤ blockNumerator t J + (remainderBound (Nat.nth Nat.Prime (t+J)) : ℕ) := by
  rw [← blockNumerator_add_gapTail]
  apply add_le_add_right
  rw [gapTail_eq]
  have h := primeTail_le (t+J)
  have ht : t+J ≤ Nat.nth Nat.Prime (t+J) := Nat.le_nth (fun hf ↦ (Nat.infinite_setOfPred_prime hf).elim)
  have hl : ((t+J : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime (t+J) : ℝ) := by exact_mod_cast ht
  unfold remainderBound
  push_cast
  apply le_trans (sub_le_self _ (by positivity))
  apply h.trans
  push_cast at hl ⊢
  gcongr

/-- A pure finite-prime test. The preceding block can have nonzero carry
residue, provided the terminal packet leaves room below the indicated bound. -/
theorem irrational_of_finite_residue_packets
    (h : ∀ B : ℕ, ∃ n L J : ℕ,
      B * (2^J * (blockNumerator n L % 2^L) + blockNumerator (n+L) J +
        remainderBound (Nat.nth Nat.Prime (n+L+J))) < 2^(L+J)) :
    Irrational primeSeries := by
  rintro ⟨q,hq⟩
  obtain ⟨n,L,J,hs⟩ := h q.den
  have hb := terminalResidueBound_proof q hq n L
  have ht := gapTail_packet_le (n+L) J
  have HH : (q.den : ℝ) * ((2 : ℝ)^J * ((blockNumerator n L % 2^L : ℕ) : ℝ) +
      blockNumerator (n+L) J + remainderBound (Nat.nth Nat.Prime (n+L+J))) <
      (2 : ℝ)^(L+J) := by exact_mod_cast hs
  rw [pow_add] at HH
  have hb' := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2^J)
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ q.den)
  linarith

/-- An unbounded supply of matching finite congruence blocks and exit packets
suffices for irrationality of the actual series. -/
theorem irrational_of_finite_packets
    (h : ∀ B : ℕ, ∃ n L J : ℕ,
      (∀ j < L, 2^(j+1) ∣ Nat.nth Nat.Prime (n+j+1)-Nat.nth Nat.Prime (n+j)) ∧
      B * (blockNumerator (n+L) J + remainderBound (Nat.nth Nat.Prime (n+L+J))) < 2^(L+J)) :
    Irrational primeSeries := by
  apply congruenceExitCriterion_proof
  intro B
  obtain ⟨n,L,J,hm,hs⟩ := h B
  refine ⟨n,L,hm,?_⟩
  have H := gapTail_packet_le (n+L) J
  have hh : (B : ℝ) * ((blockNumerator (n+L) J : ℝ) + remainderBound (Nat.nth Nat.Prime (n+L+J))) <
      (2 : ℝ)^(L+J) := by exact_mod_cast hs
  rw [pow_add] at hh
  apply lt_of_mul_lt_mul_right (a := (2 : ℝ)^J) _ (by positivity)
  have ht := mul_le_mul_of_nonneg_left H (by positivity : (0 : ℝ) ≤ B)
  linarith

end RokickiConstant.GapCarry
