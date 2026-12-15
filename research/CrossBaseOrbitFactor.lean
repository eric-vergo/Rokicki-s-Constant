/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitPhase

/-! # A signed orbit on a quotient of the reduced denominator -/

namespace RokickiConstant.CrossBase.Orbit

variable {q Q R n : ℕ} {w : ℕ → ℕ} {a : ℤ}

private theorem outside {N : ℕ} {e : ℤ}
    (h : -(q : ℤ) ≤ 3 * ((N : ℤ) - q * e) ∧ 3 * ((N : ℤ) - q * e) ≤ q) :
    3 * (N % q) ≤ q ∨ 2 * q ≤ 3 * (N % q) := by
  have hd : (N % q : ℕ) + (q : ℤ) * (N / q : ℕ) = N := by exact_mod_cast Nat.mod_add_div N q
  rcases le_or_gt e (N / q : ℕ) with he | he
  · have := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg q)
    omega
  · have := mul_le_mul_of_nonneg_left (show ((N / q : ℕ) : ℤ) + 1 ≤ e by omega)
      (Int.natCast_nonneg q)
    rw [mul_add, mul_one] at this
    omega

theorem shift (hw : ∀ i, w i ≤ 1) (k : ℕ) :
    ∃ z : ℤ, (4 : ℝ) ^ k * expansionTail 4 w 0 - expansionTail 4 w k = z := by
  have h := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
    (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)) k
  rw [← expansionTail_zero] at h
  exact ⟨(∑ i ∈ Finset.range k, (w i : ℤ) * 4 ^ (k - 1 - i)), by simpa using h⟩

private theorem orbit (hw : ∀ i, w i ≤ 1) {z : ℤ} (hz : z ≠ 0)
    (he : q * (expansionTail 4 w n - expansionTail 4 w 0) = (z : ℝ)) : signedOrbit q := by
  let Y := expansionTail 4 w
  have bound (k : ℕ) : Y k ∈ Set.Icc 0 (1 / 3) := by
    have h := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw k
    norm_num at h
    exact h
  have hd (i j : ℕ) : -(q : ℝ) ≤ 3 * (q * (Y i - Y j)) ∧ 3 * (q * (Y i - Y j)) ≤ q := by
    constructor <;> nlinarith [(bound i).1, (bound i).2, (bound j).1, (bound j).2]
  change q * (Y n - Y 0) = (z : ℝ) at he
  have hb := hd n 0
  rw [he] at hb
  have h : -(q : ℤ) ≤ 3 * z ∧ 3 * z ≤ q := by exact_mod_cast hb
  refine ⟨z.natAbs, by omega, by omega, ?_⟩
  intro j
  obtain ⟨f, hf⟩ := shift hw n
  obtain ⟨g, hg⟩ := shift hw j
  obtain ⟨k, hk⟩ := shift hw (n + j)
  rw [pow_add] at hk
  let e := k - 4 ^ j * f - g
  have hh : (4 : ℝ) ^ j * z - q * e = q * (Y (n + j) - Y j) := by
    dsimp [e, Y] at *
    push_cast
    linear_combination (q : ℝ) * hk - (q : ℝ) * 4 ^ j * hf - (q : ℝ) * hg - 4 ^ j * he
  have hu := hd (n + j) j
  rw [← hh] at hu
  have ht : -(q : ℤ) ≤ 3 * (4 ^ j * z - q * e) ∧ 3 * (4 ^ j * z - q * e) ≤ q := by
    exact_mod_cast hu
  rcases le_or_gt 0 z with h | h
  · apply outside (e := e)
    push_cast
    rwa [abs_of_nonneg h]
  · apply outside (e := -e)
    push_cast
    rw [abs_of_neg h, mul_neg, mul_neg]
    omega

set_option maxHeartbeats 400000 in
/-- Fixing a denominator factor by a rotation produces a signed difference
on the remaining grid. Reduction ensures this difference cannot vanish
unless that rotation fixes the entire grid. -/
theorem factor (hw : ∀ i, w i ≤ 1) (ha : IsCoprime (Q : ℤ) a)
    (hy : Q * expansionTail 4 w 0 = (a : ℝ))
    (hQ : 0 < Q) (he : Q = q * R) (hr : R ∣ 4 ^ n - 1) :
    Q ∣ 4 ^ n - 1 ∨ signedOrbit q := by
  have hpos : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by decide)
  obtain ⟨m, hm⟩ := hr
  have hm' : (4 : ℝ) ^ n - 1 = R * m := by exact_mod_cast hm
  have he' : (Q : ℝ) = q * R := by exact_mod_cast he
  obtain ⟨b, hb⟩ := shift hw n
  let z := (m : ℤ) * a - q * b
  have hz : (q : ℝ) * (expansionTail 4 w n - expansionTail 4 w 0) = z := by
    dsimp [z]
    push_cast
    linear_combination -(q : ℝ) * hb + (q : ℝ) * expansionTail 4 w 0 * hm' +
      (m : ℝ) * hy - (m : ℝ) * expansionTail 4 w 0 * he'
  by_cases h : z = 0
  · left
    have hq : (q : ℝ) ≠ 0 := by
      exact_mod_cast (show q ≠ 0 by intro h; simp [h] at he; omega)
    rw [h, Int.cast_zero, mul_eq_zero] at hz
    rw [sub_eq_zero.mp (hz.resolve_left hq)] at hb
    have h' : ((4 : ℝ) ^ n - 1) * a = Q * b := by
      linear_combination (Q : ℝ) * hb - (4 ^ n - 1) * hy
    have h'' : (Q : ℤ) ∣ ((4 ^ n - 1 : ℕ) : ℤ) * a := ⟨b, by exact_mod_cast h'⟩
    exact Int.natCast_dvd_natCast.mp (ha.dvd_of_dvd_mul_right h'')
  · exact .inr (orbit hw h hz)

end RokickiConstant.CrossBase.Orbit

#print axioms RokickiConstant.CrossBase.Orbit.factor
