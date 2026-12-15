/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighMixed
import research.PrimeLagBandLattice

/-! # Shifted second moment for the same clipped level-r test -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {r : ℕ}

private theorem square_shift (r n h : ℕ) :
    let Y := oddPrime n
    let Z := oddPrime (2*n)
    symShift Z (sample r n) (sample r n) h = scale n ^ 2 *
      ∑ i ∈ Ico Y (Z-h), test (level r n) 20 i * test (level r n) 20 (i+h) := by
  intro Y Z
  have he (i : ℕ) : (if i+h < Z then
      sample r n i * sample r n (i+h) + sample r n (i+h) * sample r n i else 0) =
        if i ∈ Ico Y (Z-h) then 2 * (scale n ^ 2 *
          (test (level r n) 20 i * test (level r n) 20 (i+h))) else 0 := by
    simp only [sample,clipped,Y,Z,mem_Ico]
    split_ifs <;> first | omega | ring
  rw [symShift]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.sub_le _ _))),
    ← mul_sum,← mul_sum]
  ring

private theorem scale_identity {n : ℕ} (hn : 0 < n) :
    scale n ^ 2 * ((oddPrime (2*n)-oddPrime n:ℕ):ℝ) = scale n * n := by
  have hp : 0 < oddPrime (2*n) - oddPrime n :=
    Nat.sub_pos_of_lt (oddPrime_strictMono (by omega))
  rw [sq,mul_assoc]
  congr 1
  rw [scale,testScale,interval_count,div_mul_cancel₀ _ (by positivity)]

private theorem error_size (hr₀ : 2 ≤ r) (A j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ (Real.log n)^A →
      ((level r n:ℝ)^42)^2 * (euler (allPrimes (level r n)))^2 * (1+(h:ℝ)) ≤
        n / (Real.log n)^j := by
  have ht := (log_power_ratio (4+A+j) (by norm_num : (0:ℝ) < 2/3)).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,levelLaw_proof hr₀,level_euler hr₀,
    log_top.eventually_ge_atTop 1,eventually_gt_atTop 0] with n he hy hu hl hn h hh
  have hp := zero_lt_one.trans_le hl
  have he' := (div_le_one (by positivity : 0 < (n:ℝ)^((2:ℝ)/3))).mp
    (show 2 * (Real.log n)^(4+A+j) / (n:ℝ)^((2:ℝ)/3) ≤ 1 by rwa [mul_div_assoc])
  have hr : ((level r n:ℝ)^42)^2 ≤ (n:ℝ)^((1:ℝ)/3) := by
    have hq := (Nat.pow_le_pow_right (pow_pos (zero_lt_two.trans_le hy.1) 42)
      (by omega : 2 ≤ 2*r)).trans hy.2.1
    exact le_trans (by exact_mod_cast hq : ((level r n:ℝ)^42)^2 ≤ cutoff n)
      (Nat.floor_le (by positivity))
  have ha : 1+(h:ℝ) ≤ 2 * (Real.log n)^A := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hl) hh
  rw [le_div_iff₀ (by positivity)]
  have hb := euler_pos (B := allPrimes (level r n)) all_prime
  calc
    _ ≤ (n:ℝ)^((1:ℝ)/3) * ((Real.log n)^2)^2 * (2 * (Real.log n)^A) * (Real.log n)^j := by
      gcongr
    _ = (n:ℝ)^((1:ℝ)/3) * (2 * (Real.log n)^(4+A+j)) := by rw [pow_add,pow_add]; ring
    _ ≤ (n:ℝ)^((1:ℝ)/3) * (n:ℝ)^((2:ℝ)/3) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),show (1:ℝ)/3+2/3=1 by norm_num,
        Real.rpow_one]

theorem squareRate (hr₀ : 2 ≤ r) : shiftRate r (sample r) := by
  intro A j
  filter_upwards [error_size hr₀ A j,log_power_le A,levelLaw_proof hr₀,small_scale,
    eventually_gt_atTop 0] with n he hu hy hs hn h hh
  have h₁ : h ≤ n := by exact_mod_cast hh.trans hu
  have h₂ : oddPrime n + n ≤ oddPrime (2*n) := by
    simpa [two_mul,add_comm] using oddPrime_strictMono.add_le_nat n n
  have hb := latticeBound_proof _ _ _ h hy.1 ((Nat.add_le_add_left h₁ _).trans h₂)
  rw [square_shift,← scale_identity hn,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans
    (hb.trans (he _ hh))

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.squareRate
