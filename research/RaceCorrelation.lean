/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceCorrelationCRT

/-! # The progression and complete-period main terms agree -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

private noncomputable def hit (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d ∣ h then (d : ℝ) else 0, by simp⟩

private noncomputable def unitHit (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (d : ℝ) * reducedDensity d h, by simp⟩

private noncomputable def weight : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (μ d : ℝ) / d.totient, by simp⟩

private theorem hit_mult (h : ℕ) : (hit h).IsMultiplicative := by
  refine ⟨by simp [hit], ?_⟩
  intro a b hab
  have he : a * b ∣ h ↔ a ∣ h ∧ b ∣ h :=
    ⟨fun he ↦ ⟨dvd_of_mul_right_dvd he, dvd_of_mul_left_dvd he⟩,
      fun he ↦ hab.mul_dvd_of_dvd_of_dvd he.1 he.2⟩
  simp [hit, he]
  split_ifs <;> tauto

private theorem unitHit_mult (h : ℕ) : (unitHit h).IsMultiplicative := by
  refine ⟨by simp [unitHit, reducedDensity], ?_⟩
  intro a b hab
  simp only [unitHit, coe_mk, reducedDensity, Nat.coprime_mul_iff_left,
    Nat.totient_mul hab, Nat.cast_mul]
  split_ifs <;> first | tauto | ring

private theorem weight_mult : weight.IsMultiplicative := by
  refine ⟨by simp [weight], ?_⟩
  intro a b hab
  simp only [weight, coe_mk, Nat.totient_mul hab, isMultiplicative_moebius.2 hab,
    Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

private theorem prod_eval (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    {r : ℕ} (hr : Squarefree r) :
    ∑ d ∈ r.divisors, f d * μ (r/d) = ∏ p ∈ r.primeFactors, (f p + μ p) := by
  have hg : IsMultiplicative (μ : ArithmeticFunction ℝ) := isMultiplicative_moebius.intCast
  have he := hf.prodPrimeFactors_add_of_squarefree hg hr
  rw [prodPrimeFactors_apply hr.ne_zero, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ f x * (μ : ArithmeticFunction ℝ) y] at he
  simpa only [add_apply, intCoe_apply] using he.symm

private theorem unitHit_prime (p h : ℕ) (hp : p.Prime) :
    unitHit h p + μ p = weight p * (hit h p + μ p) := by
  have hne : (p : ℝ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp only [unitHit, weight, hit, coe_mk, reducedDensity, moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, hp.coprime_iff_not_dvd]
  by_cases hph : p ∣ h <;> simp [hph] <;> field_simp <;> ring

theorem reduced_ramanujan {r : ℕ} (hr : Squarefree r) (h : ℕ) :
    ∑ d ∈ r.divisors, (d : ℝ) * μ (r/d) * reducedDensity d h =
      ((μ r : ℝ) / r.totient) * ramanujan r h := by
  have hram : ramanujan r h = ∑ d ∈ r.divisors, hit h d * μ (r/d) := by
    unfold ramanujan
    simp [hit, ite_mul]
  have hu : ∑ d ∈ r.divisors, (d : ℝ) * μ (r/d) * reducedDensity d h =
      ∑ d ∈ r.divisors, unitHit h d * μ (r/d) := by
    apply sum_congr rfl
    intro d _
    simp only [unitHit, coe_mk]
    ring
  rw [hram, hu, prod_eval _ (unitHit_mult h) hr, prod_eval _ (hit_mult h) hr]
  change _ = weight r * _
  rw [← weight_mult.prod_primeFactors hr, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp ↦ unitHit_prime p h (Nat.prime_of_mem_primeFactors hp)

theorem divisorAverage_reduced (R B h : ℕ) :
    divisorAverage R B (fun d ↦ reducedDensity d h) = ramanujanMain R B h := by
  apply sum_congr rfl
  intro r _
  by_cases hr : Squarefree r
  · rw [reduced_ramanujan hr, ← mul_assoc, ← sq, div_pow]
  · simp [moebius_eq_zero_of_not_squarefree hr]

theorem raceCorrelationLaw_proof : raceCorrelationLaw :=
  fun R B h ↦ ⟨divisorAverage_reduced R B h, divisorAverage_crt R B h⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceCorrelationLaw_proof
