/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSyncWindow

/-! # Pulling back a five-digit block through a signed relation -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {a t i : ℕ} {s A : ℤ}

/-- Every sufficiently late aligned window obeys the local intersection test. -/
theorem window (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hr : 3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0)
    (ha : a ≤ 1) (hc : (15 : ℤ) ∣ A + s * 2 ^ t * (1 + 3 * a)) (ht : t ≤ 2 * i) :
    Allowed (normBit s (bit a i)) (normBit s (d i)) (d (2 * i)) (d (2 * i + 1))
      (d (2 * i + 2)) (d (2 * i + 3)) (d (2 * i + 4)) := by
  let r : ℚ := A / (2 ^ t * 15)
  have hr' : (r : ℝ) = A / (2 ^ t * 15) := by simp [r]
  obtain ⟨z, hz⟩ := CoprimeGrid.weighted_tail_eq (k := 2) (q := 3) (r := r) (s := s)
    hd (by decide) (by simpa [hr'] using hr) i
  obtain ⟨n, hn⟩ := phase_at ha hc ht
  rw [hr', hn] at hz
  norm_num at hz
  have hy := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd (i + 1)
  rw [expansionTail_succ (by decide) (fun j ↦ (hd j).trans_lt (by decide : 1 < 4))] at hy
  norm_num at hy
  have hx := two_pow_mul_binaryTail hd (2 * i) 5
  norm_num [Finset.sum_range_succ] at hx
  have hi := binaryTail_mem_Icc hd (2 * i + 5)
  let x : ℝ := 16 * d (2 * i) + 8 * d (2 * i + 1) + 4 * d (2 * i + 2) +
    2 * d (2 * i + 3) + d (2 * i + 4)
  have hx' : x ≤ 32 * binaryTail d (2 * i) ∧ 32 * binaryTail d (2 * i) ≤ x + 1 := by
    dsimp [x]
    constructor <;> linarith [hi.1, hi.2]
  have h : 180 * x ≤ 32 * (60 * ((z : ℝ) + n) + 15 * normBit s (d i) + 5 -
      4 * (1 + 3 * normBit s (bit a i))) ∧
      32 * (60 * ((z : ℝ) + n) + 15 * normBit s (d i) -
      4 * (1 + 3 * normBit s (bit a i))) ≤ 180 * (x + 1) := by
    have hb : bit a i ≤ 1 := by unfold bit; omega
    rcases hs with rfl | rfl <;>
      norm_num [normBit, Nat.cast_sub (hd i), Nat.cast_sub hb] at hz ⊢ <;>
      constructor <;> linarith [hx'.1, hx'.2, hy.1, hy.2]
  refine ⟨z + n, ?_⟩
  dsimp [x] at h
  exact_mod_cast h

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.window
