/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareFrequencyTargets
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Strict tail bounds and irrationality for the mixed-radix series -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

theorem modulus_succ (n : ℕ) : modulus (n + 1) = modulus n * oddPrime n := by
  simp [modulus, prod_range_succ, mul_assoc]

theorem modulus_pos (n : ℕ) : 0 < modulus n :=
  Nat.mul_pos (by decide) (prod_pos fun i _ ↦ oddPrime_pos i)

theorem modulus_strict : StrictMono modulus := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [modulus_succ]
  exact lt_mul_of_one_lt_right (modulus_pos n) (prime_oddPrime n).one_lt

theorem inv_modulus_zero : Tendsto (fun n ↦ (modulus n : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp modulus_strict.tendsto_atTop).inv_tendsto_atTop

theorem oddPrime_index {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : ∃ i, oddPrime i = p := by
  have hc := Nat.nth_count hp
  obtain ⟨i, hi⟩ : ∃ i, Nat.count Nat.Prime p = i + 1 := by
    refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.nth_prime_zero_eq_two] at hc
    omega
  exact ⟨i, by rw [oddPrime, ← hi, hc]⟩

theorem later_class (n : ℕ) {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ j, n < j ∧ oddPrime j % 4 = a := by
  obtain ⟨p, hp, hq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (oddPrime n)
    (by decide : 4 ≠ 0) (show Nat.Coprime a 4 by rcases ha with rfl | rfl <;> decide)
  obtain ⟨j, rfl⟩ := oddPrime_index hq (by have := (prime_oddPrime n).two_le; omega)
  exact ⟨j, oddPrime_strictMono.lt_iff_lt.mp hp, (show oddPrime j % 4 = a % 4 from hm).trans
    (Nat.mod_eq_of_lt (by omega))⟩

theorem partial_succ (i : ℕ) :
    partialFrequency (i + 1) = partialFrequency i +
      if oddPrime i % 4 = 1 then (modulus i : ℝ)⁻¹ - (modulus (i + 1) : ℝ)⁻¹ else 0 := by
  rw [partialFrequency, Finset.sum_range_succ]; rfl

private theorem inv_drop (i : ℕ) : (modulus (i + 1) : ℝ)⁻¹ < (modulus i : ℝ)⁻¹ := by
  rw [inv_lt_inv₀ (by exact_mod_cast modulus_pos (i + 1)) (by exact_mod_cast modulus_pos i)]
  exact_mod_cast modulus_strict (Nat.lt_succ_self i)

private theorem partial_mono : Monotone partialFrequency := by
  apply monotone_nat_of_le_succ
  intro i
  rw [partial_succ]
  split <;> linarith [inv_drop i]

private theorem upper_anti : Antitone (fun i ↦ partialFrequency i + (modulus i : ℝ)⁻¹) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [partial_succ]
  split <;> linarith [inv_drop i]

/-- The limiting sum, prior to identifying it as a density over radices. -/
noncomputable def downward : ℝ := ⨆ i, partialFrequency i

theorem downward_limit : Tendsto partialFrequency atTop (𝓝 downward) := by
  refine tendsto_atTop_ciSup partial_mono ⟨partialFrequency 0 + (modulus 0 : ℝ)⁻¹, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (le_add_of_nonneg_right (by positivity)).trans (upper_anti (Nat.zero_le n))

/-- Both bounds are strict because both prime classes occur beyond every cutoff. -/
theorem downward_tail (n : ℕ) :
    0 < downward - partialFrequency n ∧ downward - partialFrequency n < (modulus n : ℝ)⁻¹ := by
  constructor
  · obtain ⟨j, hj, h⟩ := later_class n (Or.inl rfl)
    have he := partial_succ j
    rw [if_pos h] at he
    have hu := partial_mono.ge_of_tendsto downward_limit (j + 1)
    linarith [partial_mono hj.le, inv_drop j]
  · obtain ⟨j, hj, h⟩ := later_class n (Or.inr rfl)
    have he := partial_succ j
    rw [if_neg (by omega : oddPrime j % 4 ≠ 1)] at he
    have hu := upper_anti.le_of_tendsto
      (show Tendsto _ atTop (𝓝 downward) by simpa using downward_limit.add inv_modulus_zero) (j + 1)
    have hv := upper_anti hj.le
    dsimp only at hu hv
    linarith [inv_drop j]

/-- Clearing the mixed-radix denominator gives an integer prefix. -/
theorem integral_partial (n : ℕ) :
    ∃ z : ℤ, (modulus n : ℝ) * partialFrequency n = z := by
  induction n with
  | zero => exact ⟨0, by simp [partialFrequency]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have hn : (modulus n : ℝ) ≠ 0 := by exact_mod_cast (modulus_pos n).ne'
    have hp : (oddPrime n : ℝ) ≠ 0 := by exact_mod_cast (oddPrime_pos n).ne'
    rw [partial_succ, modulus_succ, Nat.cast_mul]
    split
    · refine ⟨oddPrime n * z + oddPrime n - 1, ?_⟩
      push_cast
      rw [← hz]
      field_simp
      ring
    · refine ⟨oddPrime n * z, ?_⟩
      push_cast
      rw [← hz]
      ring

/-- Along class-three primes, a positive scaled tail is smaller than the reciprocal
of the next base. Such tails cannot have a common denominator. -/
theorem downward_irrational : Irrational downward := by
  rintro ⟨q, hq⟩
  obtain ⟨n, hn, h3⟩ := later_class q.den (Or.inr rfl)
  have hlt : (q.den : ℝ) < oddPrime n := by
    exact_mod_cast hn.trans_le (oddPrime_strictMono.id_le n)
  have hp : (modulus n : ℝ) > 0 := by exact_mod_cast modulus_pos n
  have hd : (q.den : ℝ) > 0 := by exact_mod_cast q.den_pos
  have ht := (downward_tail (n + 1)).2
  rw [partial_succ, if_neg (by omega : oddPrime n % 4 ≠ 1), add_zero, modulus_succ,
    Nat.cast_mul, ← one_div, lt_div_iff₀ (mul_pos hp (hd.trans hlt))] at ht
  have hl := (downward_tail n).1
  have hu := (mul_lt_mul_of_pos_left hlt (mul_pos hl hp)).trans_eq (mul_assoc _ _ _)
  obtain ⟨z, hz⟩ := integral_partial n
  have he : (downward - partialFrequency n) * modulus n * q.den =
      ((q.num * (modulus n : ℤ) - z * q.den : ℤ) : ℝ) := by
    push_cast
    rw [← hz, ← hq, Rat.cast_def]
    field_simp
  have hlo := mul_pos (mul_pos hl hp) hd
  have hhi := hu.trans ht
  rw [he] at hlo hhi
  have hi : 0 < q.num * (modulus n : ℤ) - z * q.den := by exact_mod_cast hlo
  have hj : q.num * (modulus n : ℤ) - z * q.den < 1 := by exact_mod_cast hhi
  omega

end RokickiConstant.EvenSquares
