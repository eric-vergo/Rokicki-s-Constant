/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunGrowthTargets
import research.CrossBaseIrrationalityTargets

/-! # The dyadic intercept bridge for the full-width multiplier -/

open Real

namespace RokickiConstant.CrossBase

/-- A rational intercept for a full-width slope must be dyadic. -/
def fullWidthDyadicIntercept : Prop :=
  ∀ (d : ℕ → ℕ) (k : ℕ), 2 ≤ k → (∀ j, d j ≤ 1) →
    (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 1) →
    ∀ (r : ℚ) (s : ℤ), (s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1)) →
      binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0 →
      ∃ (N : ℕ) (a : ℤ), (2 : ℝ) ^ N * r = a

/-- The prime-specific obstructions exclude dyadic intercepts at both full-width slopes. -/
theorem no_dyadic_intercept_of_fullWidth {k : ℕ} (hk : 2 ≤ k)
    (hpos : positiveDyadicObstruction) (hneg : negativeDyadicObstruction)
    {r : ℚ} {s : ℤ} (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
    (hr : rokickiConstant = r + s * rokickiConstantBase (2 ^ k))
    (hdy : ∃ (N : ℕ) (a : ℤ), (2 : ℝ) ^ N * r = a) : False := by
  obtain ⟨N, a, ha⟩ := hdy
  let m : ℕ := 2 ^ k - 1
  have hm₀ : 0 < m := by dsimp [m]; exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hmR : (m : ℝ) = (2 : ℝ) ^ k - 1 := by
    dsimp [m]
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rfl
  rcases hs with rfl | rfl
  · apply hpos k N m N hk hm₀ (-a)
    unfold relation
    push_cast at *
    rw [hmR]
    linear_combination (2 : ℝ) ^ N * hr + ha
  · apply hneg k N m N hk hm₀ dvd_rfl a
    unfold relation
    push_cast at *
    rw [hmR]
    linear_combination -((2 : ℝ) ^ N) * hr - ha

/-- Both signed full-width combinations of the original prime values are irrational. -/
theorem primeFullWidthIrrationality_of_intercept (h : fullWidthDyadicIntercept)
    (hpos : positiveDyadicObstruction) (hneg : negativeDyadicObstruction)
    (h₀ : ConsecutivePrimesRuns 4 1) (h₁ : ConsecutivePrimesRuns 4 3) {k : ℕ} (hk : 2 ≤ k) :
    Irrational (rokickiConstant + ((2 : ℝ) ^ k - 1) * rokickiConstantBase (2 ^ k)) ∧
      Irrational (rokickiConstant - ((2 : ℝ) ^ k - 1) * rokickiConstantBase (2 ^ k)) := by
  have hlift (r : ℚ) (s : ℤ) (hs : s = (2 : ℤ) ^ k - 1 ∨ s = -((2 : ℤ) ^ k - 1))
      (hr : rokickiConstant = r + s * rokickiConstantBase (2 ^ k)) : False := by
    apply no_dyadic_intercept_of_fullWidth hk hpos hneg hs hr
    apply h rokickiDigit k hk rokickiDigit_le_one
      (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_zero_iff)
      (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_one_iff) r s hs
    simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using hr
  constructor
  · rintro ⟨r, hr⟩
    apply hlift r (-((2 : ℤ) ^ k - 1)) (Or.inr rfl)
    push_cast
    linarith
  · rintro ⟨r, hr⟩
    apply hlift r ((2 : ℤ) ^ k - 1) (Or.inl rfl)
    push_cast
    linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.primeFullWidthIrrationality_of_intercept
