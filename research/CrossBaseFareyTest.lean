/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFareyTargets

/-! # A finite rational denominator test by neighboring fractions -/

namespace RokickiConstant.CrossBase.Farey

/-- Enclosure after scaling by a positive integer. The extra factor of three
in each endpoint accounts for the base-four tail bound of one third. -/
def bounds (C D : ℕ) (x : ℝ) : Prop :=
  ((3 * C - 1 : ℕ) : ℝ) ≤ (3 * D : ℝ) * x ∧ (3 * D : ℝ) * x ≤ (3 * C + 10 : ℝ)

/-- Search for the two denominators by the Euclidean algorithm. Only
the final determinant and endpoint inequalities are trusted. -/
def seek : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, _ => (0, 0)
  | n + 1, x, y, b, d, L =>
    if x = 0 ∨ y = 0 ∨ L < b + d then (b, d)
    else if y ≤ x then seek n (x % y) y (b + x / y * d) d L
    else seek n x (y % x) b (d + y / x * b) L

/-- A pair of neighboring fractions encloses the entire interval
strictly, and their denominators sum to more than the test threshold. -/
def bracket (C D M : ℕ) : Bool :=
  let (b, d) := seek 10000 (C % D) (D - C % D) 1 1 M
  let a := C * b / D
  let c := C * d / D + 1
  a * d + 1 == c * b && a * (3 * D) < (3 * C - 1) * b &&
    (3 * C + 10) * d < c * (3 * D) && M < b + d && 0 < b && 0 < d

/-- A test targeting just one specified denominator. -/
def gap (C D Q : ℕ) : Bool :=
  let u := (3 * C - 1) * Q / (3 * D)
  u * (3 * D) < (3 * C - 1) * Q && (3 * C + 10) * Q < (u + 1) * (3 * D)

variable {C D M Q : ℕ} {A : ℤ} {x : ℝ}

private theorem integer_box (h : bounds C D x) (hq : 0 < Q) (he : x = A / Q) :
    ((3 * C - 1 : ℕ) : ℤ) * Q ≤ (3 * D : ℤ) * A ∧
      (3 * D : ℤ) * A ≤ (3 * C + 10 : ℤ) * Q := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  rw [bounds, he, ← mul_div_assoc, le_div_iff₀ hq', div_le_iff₀ hq'] at h
  exact_mod_cast h

private theorem farey {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hdet : a * d + 1 = c * b) (ha : a * Q < b * A) (hc : d * A < c * Q) :
    b + d ≤ (Q : ℤ) := by
  have he : (Q : ℤ) = d * (b * A - a * Q) + b * (c * Q - d * A) := by
    linear_combination (Q : ℤ) * hdet
  have h₁ : 1 ≤ b * A - a * Q := by omega
  have h₂ : 1 ≤ c * Q - d * A := by omega
  linarith only [he, mul_le_mul_of_nonneg_left h₁ hd.le, mul_le_mul_of_nonneg_left h₂ hb.le]

/-- A successful bracket excludes all positive denominators up to M. -/
theorem test (h : bounds C D x) (hd : 0 < D) (hq : 0 < Q)
    (he : x = A / Q) (ht : bracket C D M) : M < Q := by
  obtain ⟨lo, hi⟩ := integer_box h hq he
  unfold bracket at ht
  generalize seek 10000 (C % D) (D - C % D) 1 1 M = z at ht
  obtain ⟨b, d⟩ := z
  let a := C * b / D
  let c := C * d / D + 1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨hdet, h₀⟩, h₁⟩, hm⟩, hb⟩, hd'⟩ := ht
  have hp : 0 < (3 * D : ℤ) := by positivity
  have hq' : 0 < (Q : ℤ) := by positivity
  have hl : (a : ℤ) * (3 * D) < ((3 * C - 1 : ℕ) : ℤ) * b := by exact_mod_cast h₀
  have hr : (3 * C + 10 : ℤ) * d < (c : ℤ) * (3 * D) := by exact_mod_cast h₁
  have ha : (a : ℤ) * Q < (b : ℤ) * A := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_right hl hq', mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg b)]
  have hc : (d : ℤ) * A < (c : ℤ) * Q := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_lt_mul_of_pos_right hr hq', mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg d)]
  have hh : (b : ℤ) + d ≤ Q :=
    farey (by positivity) (by positivity) (by exact_mod_cast hdet) ha hc
  exact lt_of_lt_of_le hm (by exact_mod_cast hh)

/-- A successful fixed-denominator test excludes that denominator. -/
theorem test_gap (h : bounds C D x) (hd : 0 < D) (hq : 0 < Q)
    (he : x = A / Q) (ht : gap C D Q) : False := by
  obtain ⟨lo, hi⟩ := integer_box h hq he
  let u := (3 * C - 1) * Q / (3 * D)
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hl : (u : ℤ) * (3 * D) < ((3 * C - 1 : ℕ) : ℤ) * Q := by exact_mod_cast ht.1
  have hr : (3 * C + 10 : ℤ) * Q < (u + 1 : ℤ) * (3 * D) := by exact_mod_cast ht.2
  have hp : 0 < (3 * D : ℤ) := by positivity
  have ha : (u : ℤ) < A := lt_of_mul_lt_mul_left (by linarith only [hl, lo]) hp.le
  have hb : A < (u : ℤ) + 1 := lt_of_mul_lt_mul_left (by linarith only [hr, hi]) hp.le
  omega

end RokickiConstant.CrossBase.Farey

#print axioms RokickiConstant.CrossBase.Farey.test
#print axioms RokickiConstant.CrossBase.Farey.test_gap
