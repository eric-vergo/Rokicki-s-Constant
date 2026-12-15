/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPairCounterTargets
import research.PrimeXorBlockSource
import research.PrimeXorParityLimit

/-! # All pair frequencies are uniform in a nonnormal parity code -/

open Filter Topology Finset
namespace RokickiConstant
open GapWords DampedRace PrimeXor

private theorem single_symbol (x a : Bit) :
    (if x = a then (1:ℝ) else 0) * 2 = 1 + sign a * sign x := by
  have h : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a = b := by decide
  have := h a x
  unfold sign
  split_ifs <;> norm_num <;> grind

private theorem pair_expand (x : ℕ → Bit) (a b : Bit) (i d : ℕ) (hd : 0 < d) :
    (if x i = a ∧ x (i+d) = b then (1:ℝ) else 0) =
      (1 + sign a * character x {0} i + sign b * character x {d} i +
        sign a * sign b * character x {0,d} i)/4 := by
  have hh : (if x i = a ∧ x (i+d) = b then (1:ℝ) else 0) =
      (if x i = a then (1:ℝ) else 0) * (if x (i+d) = b then (1:ℝ) else 0) := by
    split_ifs <;> simp_all
  rw [hh]
  simp only [character,prod_insert (show (0:ℕ) ∉ ({d} : Finset ℕ) by simp [hd.ne]),
    prod_singleton,add_zero]
  have he := congrArg₂ (· * ·) (single_symbol (x i) a) (single_symbol (x (i+d)) b)
  linarith only [he]

theorem pairCounterLaw_proof : pairCounterLaw := by
  obtain ⟨y,hy⟩ := blockSourceLaw_proof 4 (by decide)
  let x := parityCode 4 y
  refine ⟨x,parity_not_normal (by decide) hy,fun d hd a b ↦ ?_⟩
  have h₀ := parity_bias_zero (by decide) hy (I := {0}) (by simp)
  have h₁ := parity_bias_zero (by decide) hy (I := {d}) (by simp)
  have h₂ := parity_bias_zero (by decide) hy (I := {0,d}) (by simp [hd.ne])
  have h := (((h₀.const_mul (sign a)).const_add 1).add
    (h₁.const_mul (sign b))).add (h₂.const_mul (sign a * sign b))
  have ht := h.div_const 4
  simp only [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : 0 < (N:ℝ) := by positivity
  rw [← sum_boole]
  simp_rw [pair_expand x a b _ d hd]
  simp only [bias, ← sum_div, sum_add_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul,mul_one,x]
  field_simp

end RokickiConstant

#print axioms RokickiConstant.pairCounterLaw_proof
