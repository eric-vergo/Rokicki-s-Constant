/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareLeast

/-! # A finite criterion for two eligible populations to have the same limiting bias -/

namespace RokickiConstant.EvenSquares

private theorem same_deletions {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : classMass b = classMass c) : deletions b = deletions c := by
  obtain ⟨r, hr⟩ := affine_mass hb
  obtain ⟨s, hs⟩ := affine_mass hc
  have he : ((2 : ℚ) ^ deletions b - 2 ^ deletions c) = 0 := by
    by_contra hne
    have hi := (irrational_ratCast_mul_iff (q := (2 : ℚ) ^ deletions b - 2 ^ deletions c)).mpr
      ⟨hne, Real.irrational_rokickiConstant'⟩
    apply hi.ne_rat (s - r)
    push_cast
    rw [hr, hs] at h
    linarith
  exact pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (sub_eq_zero.mp he)

private theorem irrational_tail {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Irrational (binaryTail (bit b) n) := by
  induction n with
  | zero => rw [← classMass_eq]; exact irrational_mass hb
  | succ n ih =>
    rw [binaryTail_succ (bit_le b), irrational_sub_natCast_iff]
    simpa using (irrational_natCast_mul_iff (n := 2)).mpr ⟨by decide, ih⟩

private theorem bit_three {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Nat.nth (fresh b) n % 4 = 3 ↔ 1 / 2 < binaryTail (bit b) n := by
  have hne : binaryTail (bit b) n ≠ 1 / 2 := by
    simpa using (irrational_tail hb n).ne_rat (1 / 2)
  have he := binaryTail_succ (bit_le b) n
  have ht := binaryTail_mem_Icc (bit_le b) (n + 1)
  unfold bit at he ht hne ⊢
  split at he
  next h =>
    rw [Nat.cast_one] at he
    exact iff_of_true h (lt_of_le_of_ne (by linarith [ht.1]) hne.symm)
  next h =>
    rw [Nat.cast_zero] at he
    exact iff_of_false h (not_lt_of_ge (by linarith [ht.2]))

private theorem same_digits {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : classMass b = classMass c) (n : ℕ) :
    Nat.nth (fresh b) n % 4 = Nat.nth (fresh c) n % 4 := by
  have step (i : ℕ) (hi : binaryTail (bit b) i = binaryTail (bit c) i) :
      Nat.nth (fresh b) i % 4 = Nat.nth (fresh c) i % 4 := by
    have he := bit_three hb i
    rw [hi, ← bit_three hc i] at he
    have hb' := fresh_mod_four (Nat.nth_mem_of_infinite (fresh_infinite hb) i)
    have hc' := fresh_mod_four (Nat.nth_mem_of_infinite (fresh_infinite hc) i)
    omega
  apply step
  induction n with
  | zero => rwa [← classMass_eq, ← classMass_eq]
  | succ n ih =>
    have hd : bit b n = bit c n := by unfold bit; rw [step n ih]
    rw [binaryTail_succ (bit_le b), binaryTail_succ (bit_le c), ih, hd]

/-- The deletion count aligns the remaining tails. Only a finite prefix needs comparison. -/
theorem collision_iff {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) :
    classMass b = classMass c ↔ deletions b = deletions c ∧
      ∀ j < max b c, Nat.nth (fresh b) j % 4 = Nat.nth (fresh c) j % 4 := by
  refine ⟨fun h ↦ ⟨same_deletions hb hc h, fun j _ ↦ same_digits hb hc h j⟩, ?_⟩
  rintro ⟨hd, he⟩
  unfold classMass
  apply tsum_congr
  intro j
  by_cases hj : j < max b c
  · rw [he j hj]
  · rw [nth_shift hb (by omega : b ≤ j + 2), nth_shift hc (by omega : c ≤ j + 2), hd]

end RokickiConstant.EvenSquares
