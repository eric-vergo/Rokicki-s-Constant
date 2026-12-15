/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCarryTargets

/-! # Carry bounds stable under small perturbations of the sum -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Add

theorem bit_le (y : ℝ) (i : ℕ) : bit y i ≤ 1 := by
  unfold bit
  omega

theorem bit_prime (i : ℕ) : bit rokickiConstant i = rokickiDigit i := by
  have hρ : 0 ≤ rokickiConstant := by unfold rokickiConstant; positivity
  unfold bit
  rw [← Int.natCast_floor_eq_floor (by positivity)]
  have hmod := congrArg Int.toNat (Int.natCast_mod ⌊(2:ℝ)^(i+1)*rokickiConstant⌋₊ 2)
  norm_num only [Int.toNat_natCast, Nat.cast_ofNat] at hmod
  rw [← hmod, nat_floor_two_pow_succ_mul_rokickiConstant_mod_two]

private theorem bit_step (y : ℝ) (i : ℕ) :
    ⌊(2:ℝ)^(i+1) * y⌋ = 2 * ⌊(2:ℝ)^i * y⌋ + bit y i := by
  have h : ⌊(2:ℝ)^(i+1) * y⌋ / ((2:ℕ) : ℤ) = ⌊(2:ℝ)^i * y⌋ := by
    rw [← Int.floor_div_natCast (n := 2), Nat.cast_ofNat, pow_succ]
    congr 1
    ring
  unfold bit
  omega

/-- Excess of the output prefix over the two input prefixes. -/
noncomputable def carry (y : ℝ) (d i : ℕ) : ℤ :=
  ⌊(2:ℝ)^i * y⌋ - ⌊(2:ℝ)^i * rokickiConstant⌋ - ⌊(2:ℝ)^(i+d) * rokickiConstant⌋

theorem carry_step (y : ℝ) (d i : ℕ) :
    carry y d (i+1) = 2 * carry y d i + bit y i - rokickiDigit i - rokickiDigit (i+d) := by
  unfold carry
  rw [show i+1+d = i+d+1 by omega, bit_step, bit_step, bit_step, bit_prime, bit_prime]
  ring

private theorem coarse {y : ℝ} {n d : ℕ}
    (he : |y - (2^d + 1) * rokickiConstant| ≤ 1 / 2^(4*n))
    (i : ℕ) (hi : i ≤ 4*n) : -1 ≤ carry y d i ∧ carry y d i ≤ 2 := by
  have ht : |(2:ℝ)^i * (y - (2^d + 1) * rokickiConstant)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^i)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hi
  have h : -2 < (carry y d i : ℝ) ∧ (carry y d i : ℝ) < 3 := by
    unfold carry
    push_cast
    have h₁ := Int.floor_le ((2:ℝ)^(i+d) * rokickiConstant)
    have h₂ := Int.lt_floor_add_one ((2:ℝ)^(i+d) * rokickiConstant)
    have h₃ := Int.floor_le ((2:ℝ)^i * rokickiConstant)
    have h₄ := Int.lt_floor_add_one ((2:ℝ)^i * rokickiConstant)
    have h₅ := Int.floor_le ((2:ℝ)^i * y)
    have h₆ := Int.lt_floor_add_one ((2:ℝ)^i * y)
    rw [pow_add] at h₁ h₂ ⊢
    constructor <;> linarith [abs_le.mp ht]
  have h' : -2 < carry y d i ∧ carry y d i < 3 := by exact_mod_cast h
  omega

/-- Either extreme carry would have to propagate through every later position
within the precision budget. A single opposite digit stops it. -/
theorem regular {n d : ℕ} {y : ℝ}
    (hb : ∀ a : ℕ, a ≤ 1 → ∃ i ∈ Ico (2*n) (4*n), rokickiDigit i = a)
    (he : |y - (2^d + 1) * rokickiConstant| ≤ 1 / 2^(4*n))
    (i : ℕ) (hi : i ≤ 2*n) : 0 ≤ carry y d i ∧ carry y d i ≤ 1 := by
  have prop (j : ℕ) (hj : i ≤ j) :
      (carry y d i < 0 → carry y d j < 0) ∧ (1 < carry y d i → 1 < carry y d j) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have := carry_step y d j
      have := bit_le y j
      have := rokickiDigit_le_one j
      have := rokickiDigit_le_one (j+d)
      omega
  constructor
  · obtain ⟨j, hj, hj'⟩ := hb 1 (by decide)
    rw [mem_Ico] at hj
    have := prop j (by omega)
    have := coarse he (j+1) (by omega)
    have := carry_step y d j
    have := bit_le y j
    omega
  · obtain ⟨j, hj, hj'⟩ := hb 0 (by decide)
    rw [mem_Ico] at hj
    have := prop j (by omega)
    have := coarse he (j+1) (by omega)
    have := carry_step y d j
    have := rokickiDigit_le_one (j+d)
    omega

end RokickiConstant.MarkedMoments.Lag.Add

#print axioms RokickiConstant.MarkedMoments.Lag.Add.regular
