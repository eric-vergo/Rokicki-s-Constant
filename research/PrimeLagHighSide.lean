/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighRaw
import research.PrimeLagHighDepth
import research.PrimeLagBandShort

/-! # Uniform signed even moment on either side of a prime anchor -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

variable {r : ℕ}

private theorem short_size (hr : 2 ≤ r) {H L y v : ℝ} (hh : 0 ≤ H) (hl : 1 ≤ L)
    (hy : 0 ≤ y) (hu : y ≤ L) (hv : 0 ≤ v) (ht : v ≤ L) :
    (1+y)^r * (H+(1+y))^r + H^r * (1+y)^(r-1) * v ≤
      ((2:ℝ)^r*2^r + 2^r) * (L^r * (H+L)^r) := by
  have hp := zero_le_one.trans hl
  have hs : 1+y ≤ 2*L := by linarith
  have he : H+(1+y) ≤ 2*(H+L) := by linarith
  have hw : H ≤ H+L := by linarith
  rw [add_mul]
  refine add_le_add (le_trans (b := (2*L)^r * (2*(H+L))^r) (by gcongr)
    (by simp only [mul_pow]; exact le_of_eq (by ring))) ?_
  refine le_trans (b := (H+L)^r * (2*L)^(r-1) * (2*L)) (by
    have hv' : v ≤ 2*L := by linarith
    gcongr) ?_
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r),mul_pow]
  exact le_of_eq (by ring)

theorem sideLaw_of_rate (hr : 2 ≤ r) (hv : rate r (2*r)) : sideLaw r := by
  obtain ⟨C,hC,K,hc⟩ := completeMoment_proof r
  let M := (2:ℝ)^r*2^r + 2^r
  have hm : 0 < M := by unfold M; positivity
  refine ⟨C*M+1,by positivity,fun A ↦ ?_⟩
  filter_upwards [raw_compare hv A,short_log A K zero_le_one,levelLaw_proof hr,
    log_top.eventually_ge_atTop 1] with n he ht hy hl H hh right
  have hp := zero_le_one.trans hl
  by_cases h : 2 ≤ H
  · refine (he H hh right).trans ?_
    have h₁ : 1 ≤ H := by omega
    have h₂ : 0 ≤ log H := log_nonneg (by exact_mod_cast h₁)
    have h₃ : (log H)^K ≤ log n :=
      (pow_le_pow_left₀ h₂ (le_add_of_nonneg_left zero_le_one) K).trans
        (by simpa only [one_mul] using ht H h₁ hh)
    have h₄ := short_size hr (Nat.cast_nonneg H) hl
      (log_nonneg (by exact_mod_cast (show 1 ≤ level r n from le_trans (by decide) hy.1)))
      hy.2.2.2 (pow_nonneg h₂ _) h₃
    have h₅ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hc _ H hy.1 h).trans (mul_le_mul_of_nonneg_left h₄ hC.le))) (Nat.cast_nonneg (α := ℝ) n)
    have h₆ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := r) hl)
        (one_le_pow₀ (n := r) (hl.trans (le_add_of_nonneg_left (Nat.cast_nonneg H)))))
    unfold M
    linarith only [h₅,h₆]
  have hz (p : ℕ) : side r n H right p = 0 := by
    interval_cases H
    · simp [side]
    simp [side,show Ioc 0 1 = ({1} : Finset ℕ) by decide,turnRe]
  simp only [hz,zero_pow (by omega : 2*r ≠ 0),sum_const_zero]
  positivity

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.sideLaw_of_rate
