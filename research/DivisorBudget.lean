/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DivisorBudgetTargets
import research.RamanujanRace

/-! # Controlling the divisor coefficients by the zero-shift sum -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

private noncomputable def g : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (μ d : ℝ)^2 / d.totient, by simp⟩

private noncomputable def dg : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (d : ℝ) * g d, by simp⟩

private theorem g_nonneg (d : ℕ) : 0 ≤ g d := by
  simp only [g, coe_mk]
  positivity

private theorem g_mult : g.IsMultiplicative := by
  refine ⟨by simp [g], ?_⟩
  intro a b h
  simp only [g, coe_mk, isMultiplicative_moebius.2 h, Nat.totient_mul h,
    Int.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

private theorem dg_mult : dg.IsMultiplicative := by
  refine ⟨by simp [dg, g], ?_⟩
  intro a b h
  simp only [dg, coe_mk, g_mult.2 h, Nat.cast_mul]
  ring

private theorem dg_le {R d : ℕ} (hd : d ≤ R) : (d : ℝ) * g d ≤ ramanujanMain R 1 0 := by
  rw [ramanujanMain_zero]
  change dg d ≤ ∑ r ∈ testModuli R 1, g r
  by_cases hs : Squarefree d
  · have he : dg d = ∑ r ∈ d.divisors, g r := by
      rw [← dg_mult.prod_primeFactors hs, ← g_mult.prodPrimeFactors_one_add_of_squarefree hs]
      apply prod_congr rfl
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hn : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp'.ne_one)
      simp [dg, g, moebius_apply_prime hp', Nat.totient_prime hp', Nat.cast_sub hp'.one_le]
      field_simp
      ring
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ ↦ g_nonneg r)
    intro r hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr,
      (Nat.le_of_dvd hs.ne_zero.bot_lt (Nat.dvd_of_mem_divisors hr)).trans hd⟩,
      Nat.coprime_one_right _⟩
  · have he : dg d = 0 := by simp [dg, g, moebius_eq_zero_of_not_squarefree hs]
    rw [he]
    exact sum_nonneg fun r _ ↦ g_nonneg r

private theorem coeff_le (r d : ℕ) (hd : d ∣ r) :
    |(μ r : ℝ) / r.totient| * |(d : ℝ) * μ (r/d)| ≤ (d : ℝ) * g d * g (r/d) := by
  by_cases hs : Squarefree r
  · have hf := Nat.mul_div_cancel' hd
    obtain ⟨hc, _, hm⟩ := Nat.squarefree_mul_iff.mp (hf.symm ▸ hs : Squarefree (d * (r/d)))
    have he {a : ℕ} (ha : Squarefree a) : |(μ a : ℝ)| = 1 := by
      rw [moebius_apply_of_squarefree ha]
      simp
    have hg : g r = 1 / (r.totient : ℝ) := by
      simp only [g, coe_mk, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree hs, Int.cast_one]
    rw [abs_div, abs_mul, he hs, he hm, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), mul_one, ← hg, mul_assoc, ← g_mult.2 hc, hf, mul_comm]
  · rw [moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_div, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (g_nonneg d)) (g_nonneg _)

private theorem sub_sum_le (R B d : ℕ) :
    ∑ r ∈ (testModuli R B).filter (d ∣ ·), g (r/d) ≤ ramanujanMain R 1 0 := by
  let S := (testModuli R B).filter (d ∣ ·)
  have hi : Set.InjOn (fun r ↦ r/d) S := by
    intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (d * ·) he).trans hb')
  have ht : S.image (fun r ↦ r/d) ⊆ testModuli R 1 := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    obtain ⟨hr', hdr⟩ := mem_filter.mp hr
    obtain ⟨hr0, hrR⟩ := mem_Icc.mp (mem_filter.mp hr').1
    have hp : 0 < r / d := Nat.pos_of_ne_zero fun he ↦ by
      have := Nat.mul_div_cancel' hdr
      rw [he, mul_zero] at this
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.div_le_self _ _).trans hrR⟩,
      Nat.coprime_one_right _⟩
  rw [ramanujanMain_zero]
  have he := sum_le_sum_of_subset_of_nonneg (f := fun m ↦ g m) ht (fun m _ _ ↦ g_nonneg m)
  rw [sum_image hi] at he
  exact he


theorem divisorBudgetLaw_proof : divisorBudgetLaw := by
  intro R B E hE
  let S := testModuli R B
  let C := fun r d : ℕ ↦ |(μ r : ℝ) / r.totient| * |(d : ℝ) * μ (r/d)|
  have he (r : ℕ) (hr : r ∈ S) : r.divisors = S.filter (· ∣ r) := by
    have hp := mem_Icc.mp (mem_filter.mp hr).1
    ext d
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hd, _⟩ ↦ ⟨?_, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
    have hpos := Nat.pos_of_dvd_of_pos hd hp.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd hp.1 hd).trans hp.2⟩,
      (mem_filter.mp hr).2.coprime_dvd_left hd⟩
  have hg : 0 ≤ ramanujanMain R 1 0 := by
    rw [ramanujanMain_zero]
    exact sum_nonneg fun r _ ↦ g_nonneg r
  have hc (d : ℕ) (hd : d ∈ S) :
      ∑ r ∈ S.filter (d ∣ ·), C r d ≤ (ramanujanMain R 1 0)^2 := by
    calc
      _ ≤ ∑ r ∈ S.filter (d ∣ ·), (d : ℝ) * g d * g (r/d) :=
          sum_le_sum fun r hr ↦ coeff_le _ _ (mem_filter.mp hr).2
      _ ≤ _ := by
        rw [← mul_sum, sq]
        exact mul_le_mul (dg_le (mem_Icc.mp (mem_filter.mp hd).1).2) (sub_sum_le R B d)
          (sum_nonneg fun r _ ↦ g_nonneg _) hg
  have hr : divisorBudget R B E =
      ∑ r ∈ S, ∑ d ∈ S, if d ∣ r then C r d * E d else 0 := by
    apply sum_congr rfl
    intro r hr
    rw [← sum_filter, ← he r hr, mul_sum]
    exact sum_congr rfl fun d _ ↦ (mul_assoc _ _ _).symm
  rw [hr, sum_comm, mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc d hd) (hE d)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.divisorBudgetLaw_proof
