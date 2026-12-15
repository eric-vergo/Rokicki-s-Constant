/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerRecover
import research.external.StammerDiscrepancy

/-! # The prime digit interval and a later change in the precision margin -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower
open Stammer

/-- A constant continuation over the entire margin would violate the
macroscopic period bound at period one. -/
theorem later_change : ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, 2*n ≤ j ∧ j+5 ≤ 3*n ∧
    rokickiDigit j ≠ rokickiDigit (j+1) := by
  obtain ⟨c,hc,hs⟩ := macroscopicPeriodLaw_proof
  have ht : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually (hs (1/6) (by norm_num)),eventually_ge_atTop 10] with n hn hn₀
  by_contra! he
  have hr (j : ℕ) (hj : j < n-5) : rokickiDigit (2*n+j) = rokickiDigit (2*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,← he (2*n+j) (by omega) (by omega),ih (by omega)]
  have h₁ : excess (2*n) 1 ≠ 0 := by
    have hb := rokickiDigit_le_one (2*n)
    rcases (show rokickiDigit (2*n) = 0 ∨ rokickiDigit (2*n) = 1 by omega) with h | h <;>
      norm_num [excess,h]
  have hδ : 1/6 * ((3*n:ℕ):ℝ) ≤ ((n-5:ℕ):ℝ) * (1:ℕ) := by
    have h : (3*n:ℕ) ≤ 6*(n-5) := by omega
    have h' : ((3*n:ℕ):ℝ) ≤ 6*((n-5:ℕ):ℝ) := by exact_mod_cast h
    norm_num
    push_cast at h'
    linarith only [h']
  have hp := hn (2*n) 1 (n-5) (by omega) hδ h₁ (by
    intro j hj i hi
    have hi' : i = 0 := by omega
    simpa [hi'] using hr j hj)
  have hg := Real.log_pos (show (1:ℝ) < ((3*n:ℕ):ℝ) by exact_mod_cast (show 1 < 3*n by omega))
  apply not_lt_of_ge hp
  rw [Nat.cast_one,Real.one_lt_exp_iff]
  positivity

theorem shell_excess : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    |excess n n| ≤ C*n*exp (-c*sqrt (log n)) := by
  obtain ⟨C,c,hC,hc,hs⟩ := uniform_index_bound
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  refine ⟨4*C,c,by positivity,hc,?_⟩
  filter_upwards [ht.eventually hs,eventually_gt_atTop 0] with n hn hn₀
  have hh := excess_add 0 n n
  rw [zero_add,← two_mul] at hh
  rw [show excess n n = excess 0 (2*n) - excess 0 n by rw [hh,add_sub_cancel_left]]
  refine ((abs_sub _ _).trans (add_le_add (hn _ le_rfl) (hn n (by omega)))).trans ?_
  rw [← two_mul,Erdos696.swError,Nat.cast_mul,Nat.cast_ofNat,
    show 2 * (C*(2*n*exp (-c*sqrt (log (2*n))))) = 4*C*n*exp (-c*sqrt (log (2*n))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_monotone
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  exact sqrt_le_sqrt (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem transfer_excess {J n : ℕ} {B : ℤ} (h : ∀ i ∈ Ico n (2*n),
    digit B J i = if B < 0 then 1 - rokickiDigit i else rokickiDigit i) :
    |2 * (∑ j ∈ range n, (digit B J (n+j) : ℝ)) - n| = |excess n n| := by
  by_cases hb : B < 0
  · have he : (∑ j ∈ range n, (digit B J (n+j) : ℝ)) =
        ∑ j ∈ range n, (1 - (rokickiDigit (n+j) : ℝ)) := by
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [h _ (mem_Ico.mpr (by omega)),if_pos hb,Nat.cast_sub (rokickiDigit_le_one _),
        Nat.cast_one]
    rw [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    refine (congrArg (fun a : ℝ ↦ |a|) ?_).trans (abs_neg (excess n n))
    unfold excess
    ring
  · unfold excess
    congr 3
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [h _ (mem_Ico.mpr (by omega)),if_neg hb]

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.later_change
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.shell_excess
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.transfer_excess
