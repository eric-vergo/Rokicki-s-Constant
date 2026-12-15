/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseQuartet

/-! # A second quartet for the signed difference -/

namespace RokickiConstant.CrossBase.Quartet

variable {b : ℕ → ℕ} {n m q M P : ℕ}

/-- The second quartet has weights one or two according to the parity
of the smaller exponent. -/
private theorem weighted_digits (hb : ∀ i, b i ≤ 1) (hP : 0 < P)
    (hp : Function.Periodic b P) (hz : ¬ ∀ i, b i = 0) (ho : ¬ ∀ i, b i = 1)
    (hq : q = 1 ∨ q = 2)
    (hg : ∃ a : ℤ, (4 ^ n + 1) * (q * 4 ^ m + 1) * expansionTail 4 b 0 = a) (j : ℕ) :
    b j + b (j + n) + q * (b (j + m) + b (j + m + n)) = 3 := by
  have h := proper hb hP hp hz ho
  let y := expansionTail 4 b
  have hd (i : ℕ) := (hb i).trans_lt (by decide : 1 < 4)
  refine digit_three (z := fun i ↦ y i + y (i + n) + q * (y (i + m) + y (i + m + n)))
    (d := fun i ↦ b i + b (i + n) + q * (b (i + m) + b (i + m + n))) ?_ ?_ ?_ j
  · intro i
    dsimp [y]
    rcases hq with rfl | rfl <;> push_cast <;> constructor <;>
      linarith [(h i).1, (h i).2, (h (i + n)).1, (h (i + n)).2, (h (i + m)).1, (h (i + m)).2,
        (h (i + m + n)).1, (h (i + m + n)).2]
  · let f (k : ℕ) := ∑ i ∈ Finset.range k, (b i : ℤ) * 4 ^ (k - 1 - i)
    have shift (k : ℕ) : (4 : ℝ) ^ k * y 0 - y k = f k := by
      have h := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4) hd k
      rw [← expansionTail_zero] at h
      simpa [y, f] using h
    obtain ⟨a, ha⟩ := hg
    refine ⟨a - f n - q * (f m + f (m + n)), ?_⟩
    have hmn := shift (m + n)
    rw [pow_add] at hmn
    simp only [zero_add, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    change (4 ^ n + 1) * (q * 4 ^ m + 1) * y 0 = a at ha
    linear_combination ha - shift n - (q : ℝ) * shift m - (q : ℝ) * hmn
  · intro i
    dsimp [y]
    rw [add_right_comm i 1 n, add_right_comm i 1 m, add_right_comm (i + m) 1 n]
    simp only [expansionTail_succ (by decide) hd]
    push_cast
    ring

/-- The gap at the smaller shift rules out both weight patterns.
For even weight the first pair must be complementary, so the gap
forces complementarity at the smaller shift as well. -/
theorem zero_of_gap (hb : ∀ i, b i ≤ 1) (hP : 0 < P) (hp : Function.Periodic b P)
    (hgap : ∀ i, b i + b (i + M) ≤ 1) (hq : q = 1 ∨ q = 2) (hn : q = 2 → 2 * M ∣ n)
    (hg : ∃ a : ℤ, (4 ^ n + 1) * (q * 4 ^ m + 1) * expansionTail 4 b 0 = a) :
    ∀ i, b i = 0 := by
  by_contra h
  have ho : ¬ ∀ i, b i = 1 := by
    intro h'
    have := hgap 0
    simp [h'] at this
  have hd := weighted_digits hb hP hp h ho hq hg
  rcases hq with rfl | rfl
  · have h₀ := hd 0
    have hM := hd M
    simp only [zero_add, one_mul, add_comm M n, add_comm M m, add_right_comm m M n] at h₀ hM
    have h' := hgap 0
    rw [zero_add] at h'
    have := hgap n
    have := hgap m
    have := hgap (m + n)
    omega
  · have hc (i : ℕ) : b i + b (i + n) = 1 := by
      have := hd i
      have := hb i
      have := hb (i + n)
      omega
    have hM (i : ℕ) : b i + b (i + M) = 1 := by
      have h := hc (i + M)
      rw [add_right_comm i M n] at h
      have := hc i
      have := hgap i
      have := hgap (i + n)
      omega
    have hper : Function.Periodic b (2 * M) := by
      intro i
      rw [two_mul, ← add_assoc]
      have := hM i
      have := hM (i + M)
      omega
    obtain ⟨k, hk⟩ := hn rfl
    have he : b n = b 0 := by simpa [hk, mul_comm k] using (hper.nat_mul k) 0
    have := hc 0
    rw [zero_add, he] at this
    omega

end RokickiConstant.CrossBase.Quartet

#print axioms RokickiConstant.CrossBase.Quartet.zero_of_gap
