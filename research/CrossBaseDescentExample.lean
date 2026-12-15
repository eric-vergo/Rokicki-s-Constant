/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseDescentExampleTargets

/-! # Two fixed-reading equations admit a spurious period-sixteen solution -/

namespace RokickiConstant.CrossBase

private def word (n i : ℕ) := n / 2 ^ (15 - i % 16) % 2

private def num (b n : ℕ) := ∑ j ∈ Finset.range 16, word n j * b ^ (15 - j)

private theorem digit (n i : ℕ) : word n i ≤ 1 := by unfold word; omega

private theorem period (n : ℕ) : Function.Periodic (word n) 16 := by
  intro j
  simp [word]

private theorem reading (b n : ℕ) (hb : 2 ≤ b) :
    ((b : ℝ) ^ 16 - 1) * expansionTail b (word n) 0 = num b n := by
  have htail : expansionTail b (word n) 16 = expansionTail b (word n) 0 := by
    apply tsum_congr
    intro j
    rw [zero_add, Nat.add_comm 16, period n]
  have h := pow_mul_tsum_sub_expansionTail hb (fun i ↦ (digit n i).trans_lt hb) 16
  rw [← expansionTail_zero, htail] at h
  unfold num
  push_cast
  linarith

private theorem values (n y : ℕ) (h : num 2 n = n ∧ num 4 n = y) :
    binaryTail (word n) 0 = n / 65535 ∧
    expansionTail 4 (word n) 0 = y / 4294967295 := by
  have h₂ := reading 2 n (by decide)
  have h₄ := reading 4 n (by decide)
  rw [h.1] at h₂
  rw [h.2] at h₄
  change (((2 : ℕ) : ℝ) ^ 16 - 1) * binaryTail (word n) 0 = n at h₂
  norm_num at h₂ h₄
  constructor <;> linarith

/-- Numerators 43946, 39834 and 26470 in binary over 65535 give two
successive legal equations. A third would need a base-four value above 1/3. -/
theorem twoStepsInsufficient_proof : twoStepsInsufficient := by
  have hv := values 43946 1145390148 (by decide +kernel)
  have hw := values 39834 1095057732 (by decide +kernel)
  have hu := values 26470 336925716 (by decide +kernel)
  refine ⟨word 43946, word 39834, word 26470, ?_, ?_, ⟨2, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> refine ⟨digit _, period _, ?_⟩ <;>
      norm_num [hv.1, hw.1, hu.1, Set.mem_Ioo]
  · norm_num [hv.1, hw.1]
  · norm_num [hv.1, hv.2, hw.2]
  · norm_num [hv.1, hw.1, hv.2, hu.2]
  · rintro ⟨z, hz, m, hm⟩
    have h := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hz 0
    norm_num [hv.1, hu.1, hv.2] at h hm
    have hlo : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith [h.1])
    have hhi : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [h.2])
    omega

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.twoStepsInsufficient_proof
