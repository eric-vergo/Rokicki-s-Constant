/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets
import research.PrimeLagScale

/-! # A uniform penalty for the choice of template mean -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template

private theorem zero_lag (n : ℕ) (a : ℕ) (ha : a ≤ 1) :
    2 * (lagCount n 0 a : ℝ) = n +
      (if a = 0 then 1 else -1) * ∑ i ∈ Ico n (2*n), raceSign i := by
  have h (i : ℕ) : 2 * (if rokickiDigit i = a then (1:ℝ) else 0) =
      1 + (if a = 0 then 1 else -1) * raceSign i := by
    unfold rokickiDigit raceSign oddPrime
    interval_cases a <;> split_ifs <;> norm_num <;> contradiction
  unfold lagCount
  simp only [Nat.sub_zero,Nat.add_zero,and_self,← sum_boole,mul_sum,h,sum_add_distrib,
    sum_const,Nat.card_Ico,show 2*n-n=n by omega,nsmul_eq_mul,mul_one]

private theorem total {n R : ℕ} {V : ℝ} (hr : 4 ≤ R)
    (hv : primeMeanError R 1 (oddPrime n) (oddPrime (2*n)) V) :
    |∑ i ∈ Ico n (2*n), raceSign i| ≤ 2*V := by
  have hm : lagMatches n 0 = n := by
    simp [lagMatches,show 2*n-n=n by omega]
  have h (a : ℕ) (ha : a ≤ 1) := balance hr (Nat.zero_le n) ha hv
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  rw [hm,zero_lag n 0 (by decide)] at h₀
  rw [hm,zero_lag n 1 (by decide)] at h₁
  norm_num at h₀ h₁
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁]

theorem mean_penalty {n P R : ℕ} {m V : ℝ} {f : ℕ → ℝ}
    (hb : budget n P m f) (hr : 4 ≤ R)
    (hv : primeMeanError R 1 (oddPrime n) (oddPrime (2*n)) V) :
    ∑ i ∈ Ico n (2*n), (f i + |m|) ≤ 2 * ∑ i ∈ Ico n (2*n), f i + 2*V + 4*P := by
  have hs := hb.2.2 n (2*n) le_rfl (by omega) le_rfl
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, show 2*n-n=n by omega,nsmul_eq_mul] at hs
  have he := abs_sub_le ((n:ℝ)*m) (∑ i ∈ Ico n (2*n), raceSign i) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
  rw [sum_add_distrib,sum_const,Nat.card_Ico,show 2*n-n=n by omega,nsmul_eq_mul]
  linarith only [he,hs,total hr hv]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.mean_penalty
