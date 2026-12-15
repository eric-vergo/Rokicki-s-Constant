/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitProfileTargets

/-! # Orthogonality on the full circle for the actual prime digit polynomials -/

open Filter Topology Real Finset Complex
open scoped ComplexConjugate
namespace RokickiConstant

noncomputable def digitTerm (r : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (rokickiDigit k : ℂ) * ((r:ℂ)*cexp (x*I))^(k+1)

theorem digitTerm_continuous (r : ℝ) (k : ℕ) : Continuous (digitTerm r k) := by
  unfold digitTerm
  fun_prop

private theorem orthogonal (m : ℤ) (hm : m ≠ 0) :
    (∫ x : ℝ in -Real.pi..Real.pi, cexp (↑(x*m)*I)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ cexp (t*I))
    (by exact_mod_cast hm : (m:ℝ) ≠ 0),neg_mul,integral_exp_mul_I_eq_sin,
    mul_comm Real.pi,Real.sin_int_mul_pi]
  simp

private theorem term_product (r : ℝ) (k j : ℕ) (x : ℝ) :
    digitTerm r k x * conj (digitTerm r j x) =
      ((rokickiDigit k : ℂ)*r^(k+1)*((rokickiDigit j:ℂ)*r^(j+1))) *
        cexp (↑(x*((k:ℤ)-j : ℤ))*I) := by
  simp only [digitTerm,map_mul,map_pow,conj_natCast,conj_ofReal,← Complex.exp_conj,
    conj_I,mul_pow,← Complex.exp_nat_mul]
  push_cast
  rw [← mul_assoc (rokickiDigit k:ℂ),← mul_assoc (rokickiDigit j:ℂ),mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  ring

private theorem term_integral (r : ℝ) (k j : ℕ) :
    (∫ x : ℝ in -Real.pi..Real.pi, digitTerm r k x * conj (digitTerm r j x)) =
    if k = j then (2*Real.pi:ℂ) * ((rokickiDigit k : ℂ) * ((r:ℂ)^2)^(k+1)) else 0 := by
  simp_rw [term_product]
  rw [intervalIntegral.integral_const_mul]
  split
  · subst j
    have hbit : rokickiDigit k = 0 ∨ rokickiDigit k = 1 := by
      have := rokickiDigit_le_one k
      omega
    rcases hbit with hb|hb <;> simp [hb,intervalIntegral.integral_const]
    ring
  · rename_i h
    rw [orthogonal _ (by omega),mul_zero]

theorem integral_digit_poly (r : ℝ) (N : ℕ) :
    (∫ x : ℝ in -Real.pi..Real.pi, ((‖∑ k ∈ range N, digitTerm r k x‖^2 : ℝ) : ℂ)) =
      (2*Real.pi:ℂ) * ∑ k ∈ range N, (rokickiDigit k : ℂ) * ((r:ℂ)^2)^(k+1) := by
  have hc (k j : ℕ) : Continuous (fun x ↦ digitTerm r k x * conj (digitTerm r j x)) :=
    (digitTerm_continuous r k).mul (digitTerm_continuous r j).star
  simp_rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hc k j).intervalIntegrable _ _)]
    simp [term_integral,hk]
  · intro k _
    exact (continuous_finsetSum _ (fun j _ ↦ hc k j)).intervalIntegrable _ _

end RokickiConstant
