/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagOscillation
import research.PrimeLagMajorTargets

/-! # Positive factors for the common and coprime parts of the two moduli -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

noncomputable def coef (n : ℕ) := tripleLoss n^2 / n

theorem coef_nonneg (n : ℕ) : 0 ≤ coef n := by unfold coef; positivity

theorem coef_submul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    coef (m*n) ≤ coef m * coef n := by
  unfold coef
  rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (loss_nonneg _) (loss_mul hm hn) _) (by positivity)

theorem inverse_phi {n : ℕ} (hn : Squarefree n) : 1 / (n.totient:ℝ) ≤ coef n := by
  have hp := Nat.pos_of_ne_zero hn.ne_zero
  unfold coef
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
  exact (atomBoundLaw_proof n hn).1

theorem atom_le {n : ℕ} (hn : Squarefree n) (a : ℕ) :
    |atom n a| ≤ (n.gcd a:ℝ) * coef n := by
  refine (atomBoundLaw_proof n hn).2 a |>.trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (inverse_phi hn) (Nat.cast_nonneg _)

theorem subfactor {x z : ℕ} (h : Squarefree (x*z)) (a : ℕ) :
    |atom (x*z) a| ≤ ((x.gcd a:ℝ) * coef x) * ((z.gcd a:ℝ) * coef z) := by
  obtain ⟨hc,hx,hz⟩ := Nat.squarefree_mul_iff.mp h
  rw [atom_blocks hx.ne_zero.bot_lt hz.ne_zero.bot_lt hc,abs_mul]
  exact mul_le_mul (atom_le hx _) (atom_le hz _) (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (coef_nonneg _))

theorem divisor_mass (z : ℕ) : ∑ d ∈ z.divisors, (d:ℝ) ≤ (z:ℝ)*tripleLoss z := by
  rw [← Nat.sum_div_divisors z (fun d ↦ (d:ℝ)),tripleLoss,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hp := Nat.pos_of_mem_divisors hd
  rw [← div_eq_mul_one_div]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have h : (d:ℝ)^(3/4:ℝ) ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp : 1 ≤ (d:ℝ))
      (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    (by exact_mod_cast Nat.div_mul_le_self z d)

theorem visible_split {y z : ℕ} (h : Squarefree (y*z)) (H : ℕ) :
    visible H (y*z) ≤ visible H y * ((z:ℝ)*tripleLoss z) := by
  obtain ⟨hc,hy,hz⟩ := Nat.squarefree_mul_iff.mp h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_mass z) (visible_nonneg H y))
  unfold visible
  rw [sum_divisors_blocks hy.ne_zero.bot_lt hz.ne_zero.bot_lt hc,sum_mul_sum]
  refine sum_le_sum fun d _ ↦ sum_le_sum fun e he ↦ ?_
  by_cases hde : d*e ≤ H
  · have hd := (Nat.le_mul_of_pos_right d (Nat.pos_of_mem_divisors he)).trans hde
    simp [hde,hd]
  simp only [if_neg hde]
  positivity

theorem shared_inverse {x y z : ℕ} (hu : Squarefree (x*z)) (hv : Squarefree (y*z))
    (hg : (x*z).gcd (y*z) = z) :
    1 / (((x*z).lcm (y*z)).totient:ℝ) ≤ coef x * coef y * coef z := by
  have hx := (Nat.squarefree_mul_iff.mp hu).2.1.ne_zero.bot_lt
  have hy := (Nat.squarefree_mul_iff.mp hv).2.1.ne_zero.bot_lt
  have hz := (Nat.squarefree_mul_iff.mp hv).2.2.ne_zero.bot_lt
  have he : (x*z).lcm (y*z) = x*y*z := by
    apply Nat.eq_of_mul_eq_mul_left hz
    have hh := Nat.gcd_mul_lcm (x*z) (y*z)
    rw [hg] at hh
    exact hh.trans (by ring)
  refine (inverse_phi (squarefree_lcm hu hv)).trans ?_
  rw [he]
  exact (coef_submul (Nat.mul_pos hx hy) hz).trans
    (mul_le_mul_of_nonneg_right (coef_submul hx hy) (coef_nonneg _))

theorem gcd_parts (u v : ℕ) :
    ∃ x y z : ℕ, u.gcd v = z ∧ u = x*z ∧ v = y*z := by
  refine ⟨u / u.gcd v, v / u.gcd v, u.gcd v,rfl,?_,?_⟩
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm

end RokickiConstant.MarkedMoments.Lag
