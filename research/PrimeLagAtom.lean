/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMass

/-! # Totient and Ramanujan bounds on squarefree moduli -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

theorem loss_blocks {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    tripleLoss (m*n) = tripleLoss m * tripleLoss n := by
  unfold tripleLoss
  rw [sum_divisors_blocks hm hn hc,sum_mul_sum]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ ?_
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm,one_mul]

private theorem prime_totient {p : ℕ} (hp : p.Prime) :
    (p:ℝ) / p.totient ≤ tripleLoss p ^ 2 := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hp₁ : 0 < (p:ℝ)-1 := by linarith
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,tripleLoss,
    prime_divisors hp,sum_insert (by simpa using hp.ne_one.symm),sum_singleton,
    Nat.cast_one,one_rpow,div_one]
  have h : 1/(p:ℝ) ≤ 1 / (p:ℝ)^(3/4:ℝ) :=
    one_div_le_one_div_of_le (by positivity) ((rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp.one_le : 1 ≤ (p:ℝ)) (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (rpow_one _))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (add_le_add_right h 1) 2)
  field_simp
  nlinarith only [hp₂,mul_le_mul_of_nonneg_right hp₂ hp₀.le]

private theorem prime_atom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    |atom p a| ≤ (p.gcd a:ℝ) / p.totient := by
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  rw [atom,abs_mul,abs_div,moebius_apply_prime hp,ramanujan_prime hp,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.totient)]
  by_cases hd : p ∣ a
  · rw [if_pos hd,Nat.gcd_eq_left hd,abs_of_nonneg (sub_nonneg.mpr hp₁)]
    push_cast
    rw [abs_neg,abs_one,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · simp [hd,(hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one]

theorem atomBoundLaw_proof : atomBoundLaw := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases he : q = 1
    · simp [he,tripleLoss]
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime he
    obtain ⟨m,hm⟩ : p ∣ q := Nat.minFac_dvd q
    have hsf : Squarefree (p*m) := hm ▸ hq
    obtain ⟨hc,_,hs⟩ := Nat.squarefree_mul_iff.mp hsf
    have h₀ := Nat.pos_of_ne_zero hs.ne_zero
    have hlt : m < q := hm ▸ lt_mul_of_one_lt_left h₀ hp.one_lt
    obtain ⟨ht,ha⟩ := ih m hlt hs
    rw [hm,Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul,loss_blocks hp.pos h₀ hc,mul_pow,
      ← div_mul_div_comm]
    constructor
    · exact mul_le_mul (prime_totient hp) ht (by positivity) (sq_nonneg _)
    intro a
    rw [atom_blocks hp.pos h₀ hc,abs_mul,Nat.gcd_comm,
      hc.gcd_mul,Nat.gcd_comm a p,Nat.gcd_comm a m,Nat.cast_mul,← div_mul_div_comm]
    exact mul_le_mul (prime_atom hp a) (ha a) (abs_nonneg _) (by positivity)

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.atomBoundLaw_proof
