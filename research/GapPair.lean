/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPairTargets

/-! # Exact lattice separation and the finite two-packet certificate -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries GapTailWitness

theorem signature_grid {q : ℚ} (hq : (q : ℝ) = primeSeries) (n L : ℕ) :
    ∃ z : ℤ, (q.den : ℝ) * (gapTail (n+L) + signature n L) = 2^L * z := by
  obtain ⟨z,hz⟩ := integral_gapTail hq n
  refine ⟨z - q.den * (blockNumerator n L / 2^L : ℕ), ?_⟩
  have hm : (signature n L : ℝ) + 2^L * ((blockNumerator n L / 2^L : ℕ) : ℝ) =
      blockNumerator n L := by
    unfold signature
    exact_mod_cast Nat.mod_add_div (blockNumerator n L) (2^L)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  linear_combination (q.den : ℝ) * (blockNumerator_add_gapTail n L) +
    (q.den : ℝ) * hm + (2:ℝ)^L * hz

theorem pairLatticeLaw_proof : pairLatticeLaw := by
  intro q hq n m L hsig
  obtain ⟨v,hv⟩ := signature_grid hq m L
  obtain ⟨u,hu⟩ := signature_grid hq n L
  rw [hsig] at hu
  refine ⟨v-u, ?_⟩
  rw [Int.cast_sub]
  linear_combination hv - hu

theorem future_bounds (t J : ℕ) :
    blockNumerator t J < (2:ℝ)^J * gapTail t ∧
      (2:ℝ)^J * gapTail t ≤ futureUpper t J := by
  rw [← blockNumerator_add_gapTail]
  refine ⟨lt_add_of_pos_right _ (gapTail_positive _), ?_⟩
  rw [futureUpper, Nat.cast_add, gapTail_eq]
  apply add_le_add_right
  refine (sub_le_self _ (by positivity)).trans ((primeTail_le _).trans_eq ?_)
  unfold remainderBound
  push_cast
  rfl

theorem pairExclusionLaw_proof : pairExclusionLaw := by
  intro q hq B n m L J hw
  obtain ⟨hs,hsep,hB⟩ := hw
  obtain ⟨z,hz⟩ := pairLatticeLaw_proof q hq n m L hs
  have hn := future_bounds (n+L) J
  have hm := future_bounds (m+L) J
  have ha := hn.2.trans_lt ((Nat.cast_le.mpr hsep).trans_lt hm.1)
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hg := lt_of_mul_lt_mul_left ha (by positivity)
  have ht := mul_pos hp (sub_pos.mpr hg)
  rw [hz] at ht
  have hz' : (1:ℝ) ≤ z := by
    have : 0 < (z : ℝ) := pos_of_mul_pos_right ht (by positivity)
    exact_mod_cast Int.add_one_le_of_lt (show (0:ℤ) < z by exact_mod_cast this)
  have hd : blockNumerator (n+L) J ≤ futureUpper (m+L) J := by
    exact_mod_cast (hn.1.trans (ha.trans_le hm.2)).le
  have he : (B : ℝ) * (futureUpper (m+L) J - (blockNumerator (n+L) J : ℝ)) ≤
      (2:ℝ)^(L+J) := by
    rw [← Nat.cast_sub hd]
    exact_mod_cast hB
  by_contra! hc
  have hu := mul_le_mul_of_nonneg_right (show (q.den : ℝ) ≤ B by exact_mod_cast hc)
    (sub_nonneg.mpr (Nat.cast_le.mpr hd))
  have ht' := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hm.2 (neg_lt_neg hn.1)) hp
  have hlow := mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (2:ℝ)^(L+J))
  rw [pow_add] at he hlow
  linarith [congrArg (fun t ↦ (2:ℝ)^J * t) hz]

theorem irrational_of_pairs (h : ∀ B : ℕ, ∃ n m L J : ℕ, pairWitness B n m L J) :
    Irrational primeSeries := by
  rintro ⟨q,hq⟩
  obtain ⟨n,m,L,J,hw⟩ := h q.den
  exact (lt_irrefl _) (pairExclusionLaw_proof q hq _ n m L J hw)

end RokickiConstant.GapCarry
