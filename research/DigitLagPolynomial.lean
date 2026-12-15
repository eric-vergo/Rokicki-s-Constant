/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitFourierTargets
import research.DigitOrthogonal

/-! # A Fourier mode of two differently truncated digit polynomials -/

open Filter Topology Real Finset Complex
open scoped ComplexConjugate
namespace RokickiConstant

noncomputable def modePhase (d : ℕ) (θ : ℝ) := cexp (Complex.ofReal (-(θ*(d : ℝ))) *I)

theorem modePhase_norm (d : ℕ) (θ : ℝ) : ‖modePhase d θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (-(θ*d : ℝ))

theorem modePhase_continuous (d : ℕ) : Continuous (modePhase d) := by
  unfold modePhase
  fun_prop

private theorem integral_mode (m : ℤ) :
    (∫ x : ℝ in -Real.pi..Real.pi, cexp (↑(x*m)*I)) = if m = 0 then (2*Real.pi:ℂ) else 0 := by
  split
  · rename_i hm
    simp [hm,intervalIntegral.integral_const]
    ring
  · rename_i hm
    rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ cexp (t*I))
      (by exact_mod_cast hm : (m:ℝ) ≠ 0),neg_mul,integral_exp_mul_I_eq_sin,
      mul_comm Real.pi,Real.sin_int_mul_pi]
    simp

private theorem phased_product (r : ℝ) (d k j : ℕ) (x : ℝ) :
    (digitTerm r k x * conj (digitTerm r j x)) * modePhase d x =
      ((rokickiDigit k : ℂ)*r^(k+1)*((rokickiDigit j:ℂ)*r^(j+1))) *
        cexp (↑(x*((k:ℤ)-j-d : ℤ))*I) := by
  simp only [modePhase,digitTerm,map_mul,map_pow,conj_natCast,conj_ofReal,← Complex.exp_conj,
    conj_I,mul_pow,← Complex.exp_nat_mul]
  push_cast
  rw [← mul_assoc (rokickiDigit k:ℂ),← mul_assoc (rokickiDigit j:ℂ),mul_mul_mul_comm,
    ← Complex.exp_add,mul_assoc (_*_ : ℂ) (cexp _),← Complex.exp_add]
  congr 2
  ring

private theorem phased_integral (r : ℝ) (d k j : ℕ) :
    (∫ x : ℝ in -Real.pi..Real.pi, digitTerm r k x * conj (digitTerm r j x) * modePhase d x) =
    if k = j+d then (2*Real.pi:ℂ) * (r:ℂ)^(d+2) * (lagDigit d j * ((r:ℂ)^2)^j) else 0 := by
  simp_rw [phased_product]
  rw [intervalIntegral.integral_const_mul,integral_mode]
  simp only [show ((k:ℤ)-j-d = 0) ↔ k = j+d by omega]
  split
  · rename_i h
    rw [h]
    unfold lagDigit
    push_cast
    ring
  · exact mul_zero _

noncomputable def digitPoly (r : ℝ) (N : ℕ) (θ : ℝ) := ∑ k ∈ range N, digitTerm r k θ

theorem integral_phased_poly (r : ℝ) (d N : ℕ) :
    (∫ x in -Real.pi..Real.pi, digitPoly r (N+d) x * conj (digitPoly r N x) * modePhase d x) =
      (2*Real.pi:ℂ) * (r:ℂ)^(d+2) * ∑ j ∈ range N, lagDigit d j * ((r:ℂ)^2)^j := by
  have hc (j k : ℕ) : Continuous (fun x ↦ digitTerm r k x * conj (digitTerm r j x) * modePhase d x) :=
    ((digitTerm_continuous r k).mul (digitTerm_continuous r j).star).mul (modePhase_continuous d)
  unfold digitPoly
  simp only [map_sum,mul_sum,sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hc j k).intervalIntegrable _ _)]
    have hh := mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hj) d)
    simp [phased_integral,hh]
  · intro j _
    exact (continuous_finsetSum _ (fun k _ ↦ hc j k)).intervalIntegrable _ _

end RokickiConstant
