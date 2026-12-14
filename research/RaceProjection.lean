/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceProjectionTargets

/-! # Modulated window products with all boundary translates -/

open Finset

namespace RokickiConstant.MarkedMoments

private def phase (a b : ℕ) : ℝ :=
  turnRe a * turnRe b + turnIm a * turnIm b

private theorem phase_even (a k : ℕ) : phase a (a + 2 * k) = (-1 : ℝ) ^ k := by
  unfold phase turnRe turnIm
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> first | omega | norm_num

private theorem phase_odd (a b : ℕ) (h : a % 2 ≠ b % 2) : phase a b = 0 := by
  unfold phase turnRe turnIm
  split_ifs <;> first | omega | norm_num

private noncomputable def forward (H a b : ℕ) : ℝ :=
  ∑ j ∈ range H, if b = a + 2 * (j + 1) then
    ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) else 0

private theorem backward_zero {a b : ℕ} (hab : b ≤ a) (H : ℕ) :
    forward H a b = 0 := by
  apply sum_eq_zero
  intro j _
  simp [show b ≠ a + 2 * (j + 1) by omega]

private theorem phase_forward (H a b : ℕ) (hab : a < b) :
    ((H - (b - a) : ℕ) : ℝ) * phase a b = forward H a b := by
  by_cases h : a % 2 = b % 2
  · let j := (b - a) / 2 - 1
    have hj : b = a + 2 * (j + 1) := by unfold j; omega
    unfold forward
    rw [sum_eq_single j, hj, Nat.add_sub_cancel_left, phase_even]
    · simp
    · intro k _ hk
      simp [show b ≠ a + 2 * (k + 1) by omega]
    · intro hn
      simp only [mem_range] at hn
      simp [Nat.sub_eq_zero_of_le (by omega : H ≤ 2 * (j + 1))]
  · rw [phase_odd _ _ h, mul_zero]
    symm
    apply sum_eq_zero
    intro j _
    simp [show b ≠ a + 2 * (j + 1) by omega]

private theorem phase_split (H a b : ℕ) :
    ((min a b + H - max a b : ℕ) : ℝ) * phase a b =
      (if a = b then (H : ℝ) else 0) + forward H a b + forward H b a := by
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le, show a + H - b = H - (b - a) by omega,
      phase_forward _ _ _ h, backward_zero h.le]
    simp [h.ne]
  · subst b
    have hp : phase a a = 1 := by simpa using phase_even a 0
    simp [backward_zero le_rfl, hp]
  · have hp : phase a b = phase b a := by unfold phase; ring
    rw [min_eq_right h.le, max_eq_left h.le, show b + H - a = H - (a - b) by omega, hp,
      phase_forward _ _ _ h, backward_zero h.le]
    simp [h.ne']

private theorem pulse_overlap (T H a b : ℕ) (ha : a < T) (_hb : b < T) (u v : ℝ) :
    ∑ x ∈ range (T + H), (if x ∈ Ico a (a + H) then u else 0) *
      (if x ∈ Ico b (b + H) then v else 0) =
      ((min a b + H - max a b : ℕ) : ℝ) * (u * v) := by
  let I := Ico (max a b) (min a b + H)
  have he (x : ℕ) : (if x ∈ Ico a (a + H) then u else 0) *
      (if x ∈ Ico b (b + H) then v else 0) = if x ∈ I then u * v else 0 := by
    simp only [I, mem_Ico]
    split_ifs <;> first | omega | ring
  simp_rw [he]
  rw [← sum_filter, show ((range (T + H)).filter fun x ↦ x ∈ I) = I by
    ext x
    simp only [I, mem_range, mem_filter, mem_Ico]
    omega, sum_const, nsmul_eq_mul, Nat.card_Ico]


private theorem component (T H : ℕ) (q A B : ℕ → ℝ) :
    ∑ x ∈ range (T + H), testWindow T H q A x * testWindow T H q B x =
      ∑ a ∈ range T, ∑ b ∈ range T, ((min a b + H - max a b : ℕ) : ℝ) *
        (q a * A a * (q b * B b)) := by
  unfold testWindow
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  exact sum_congr rfl fun b hb ↦
    pulse_overlap T H a b (mem_range.mp ha) (mem_range.mp hb) _ _

private theorem products (T H : ℕ) (A B : ℕ → ℝ) :
    windowProduct T H A B =
      ∑ a ∈ range T, ∑ b ∈ range T,
        ((if a = b then (H : ℝ) else 0) * A a * B b +
          forward H a b * A a * B b + forward H b a * A a * B b) := by
  rw [windowProduct, sum_add_distrib, component, component, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have h := phase_split H a b
  unfold phase at h
  linear_combination A a * B b * h

private theorem forward_sum (T H : ℕ) (A B : ℕ → ℝ) :
    ∑ a ∈ range T, ∑ b ∈ range T, forward H a b * (A a * B b + A b * B a) =
      ∑ j ∈ range H, ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) *
        (2 * symShift T A B (2 * (j + 1))) := by
  unfold symShift
  simp_rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_sum]
  rw [sum_comm (s := range H)]
  apply sum_congr rfl
  intro a _
  simp only [forward, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul, sum_ite_eq', mul_ite]

private theorem symShift_zero (T : ℕ) (A B : ℕ → ℝ) :
    symShift T A B 0 = ∑ a ∈ range T, A a * B a := by
  rw [symShift, sum_div]
  apply sum_congr rfl
  intro a ha
  simp [mem_range.mp ha]

theorem raceProjectionLaw_proof : raceProjectionLaw := by
  intro T H A B
  rw [products]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun a b ↦ forward H b a * A a * B b), add_assoc,
    ← sum_add_distrib]
  have he : ∑ a ∈ range T, ((∑ b ∈ range T, forward H a b * A a * B b) +
      ∑ b ∈ range T, forward H a b * A b * B a) =
      ∑ a ∈ range T, ∑ b ∈ range T, forward H a b * (A a * B b + A b * B a) := by
    simp only [mul_add, sum_add_distrib, mul_assoc]
  rw [he, forward_sum, shiftProjection, symShift_zero]
  have hd : ∑ a ∈ range T, ∑ b ∈ range T,
      (if a = b then (H : ℝ) else 0) * A a * B b = H * ∑ a ∈ range T, A a * B a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    simp [ite_mul, sum_ite_eq, ha, mul_assoc]
  rw [hd, mul_add]
  by_cases h : H = 0
  · simp [h]
  rw [mul_div_cancel₀ _ (by exact_mod_cast h : (H : ℝ) ≠ 0)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceProjectionLaw_proof
