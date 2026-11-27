/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunBoundary
import research.CrossBaseRepeatedDigits

/-! # Run-boundary constraints for two distinct power-of-two readings -/

namespace RokickiConstant.CrossBase

/-- Repeating each digit multiplies the start of every run by the repetition factor. -/
theorem recurrentRunStart_repeat {d : ℕ → ℕ} {k s a : ℕ} (ha : 0 < a)
    (hs : recurrentRunStart d k s) :
    recurrentRunStart (fun j ↦ d (j / a)) k ((a * s) % k) := by
  intro L N
  obtain ⟨m, hm, hp, hne, hrun⟩ := hs L N
  have ham : m ≤ a * m := by simpa using Nat.mul_le_mul_right m ha
  refine ⟨a * m, by omega, ?_, ?_, ?_⟩
  · simpa only [Nat.mul_mod, Nat.mod_mod] using congrArg (fun t ↦ a * t % k) hp
  · have he : (a * m - 1) / a = m - 1 := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Nat.mul_succ, show a * l + a - 1 = (a - 1) + a * l by omega,
        Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega : a - 1 < a)]
      simp
    simpa [he, Nat.mul_div_cancel_left _ ha] using hne
  · intro j hj
    change d ((a * m + j) / a) = d ((a * m) / a)
    rw [show a * m + j = j + a * m by omega, Nat.add_mul_div_left _ _ ha,
      Nat.mul_div_cancel_left _ ha, Nat.add_comm]
    exact hrun _ (lt_of_le_of_lt (Nat.div_le_self ..) hj)

/-- Any pair of zero-one streams can supply the readings. A run-start phase from
the first reading forces a congruence on the powers of two in the coefficients. -/
theorem runStartResidueLaw_power_readings {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) {a b s u v : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (hs : recurrentRunStart d b s) {B C : ℤ} (hB : Odd B) (hC : Odd C) {r : ℚ}
    (hr : (2 : ℝ) ^ u * B * expansionTail (2 ^ a) d 0 =
      r + (2 : ℝ) ^ v * C * expansionTail (2 ^ b) e 0) :
    (a * s + v) % b = u % b := by
  let R : ℤ := 2 ^ a - 1
  have hR : Odd R := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2 ^ l - 1, by dsimp [R]; rw [pow_succ]; ring⟩
  have hread : (R : ℝ) * expansionTail (2 ^ a) d 0 = binaryTail (fun j ↦ d (j / a)) 0 := by
    by_cases h : 2 ≤ a
    · simpa [R] using normalized_sparse_eq_repeated h hd
    · have ha' : a = 1 := by omega
      subst a
      norm_num [R, expansionTail, binaryTail]
  have hrel : (2 : ℝ) ^ u * B * binaryTail (fun j ↦ d (j / a)) 0 =
      ((R : ℚ) * r : ℚ) + (2 : ℝ) ^ v * (R * C : ℤ) * expansionTail (2 ^ b) e 0 := by
    rw [← hread]
    push_cast
    linear_combination (R : ℝ) * hr
  have hh := runStartResidueLaw_of_two_streams (fun j ↦ hd (j / a)) he hb hB (hR.mul hC)
    (recurrentRunStart_repeat ha hs) hrel
  simpa [Nat.add_mod] using hh

/-- Two run-start classes remaining distinct after multiplication by the first
base exponent exclude every rational affine relation between the readings. -/
theorem ne_power_readings_of_distinct_recurrentRunStart {d e : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (he : ∀ j, e j ≤ 1) {a b s t : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (hne : (a * s) % b ≠ (a * t) % b) (hs : recurrentRunStart d b s) (ht : recurrentRunStart d b t)
    (B C : ℤ) (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * expansionTail (2 ^ a) d 0 ≠ r + C * expansionTail (2 ^ b) e 0 := by
  intro hr
  obtain ⟨u, q, hq, hBu⟩ := int_eq_two_pow_mul_odd hB
  obtain ⟨v, p, hp, hCv⟩ := int_eq_two_pow_mul_odd hC
  rw [hBu, hCv] at hr
  push_cast at hr
  have H (i : ℕ) (hi : recurrentRunStart d b i) : (a * i + v) % b = u % b :=
    runStartResidueLaw_power_readings hd he ha hb hi hq hp hr
  exact hne (Nat.ModEq.add_right_cancel' v ((H s hs).trans (H t ht).symm))

/-- Two distinct prime run-start phases after rescaling exclude signed affine
relations between actual generating-series values at the two inverse powers. -/
theorem ne_digitSeries_power_readings_of_distinct_recurrentRunStart {a b s t : ℕ}
    (ha : 0 < a) (hb : 2 ≤ b) (hne : (a * s) % b ≠ (a * t) % b)
    (hs : recurrentRunStart Real.rokickiDigit b s) (ht : recurrentRunStart Real.rokickiDigit b t)
    (B C : ℤ) (hB : B ≠ 0) (hC : C ≠ 0) (r : ℚ) :
    (B : ℝ) * (digitSeries ((2 : ℂ) ^ a)⁻¹).re ≠
      r + C * (digitSeries ((2 : ℂ) ^ b)⁻¹).re := by
  have hFa := digitSeries_inv_natCast (2 ^ a)
  have hFb := digitSeries_inv_natCast (2 ^ b)
  push_cast at hFa hFb
  rw [hFa, hFb, Complex.ofReal_re, Complex.ofReal_re]
  simpa only [expansionTail_zero, Real.rokickiConstantBase] using
    ne_power_readings_of_distinct_recurrentRunStart Real.rokickiDigit_le_one Real.rokickiDigit_le_one
      ha hb hne hs ht B C hB hC r

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.runStartResidueLaw_power_readings
#print axioms RokickiConstant.CrossBase.ne_power_readings_of_distinct_recurrentRunStart

#print axioms RokickiConstant.CrossBase.ne_digitSeries_power_readings_of_distinct_recurrentRunStart
