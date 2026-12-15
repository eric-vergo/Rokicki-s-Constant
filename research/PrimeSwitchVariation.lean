/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAverage

/-! # The sign of the running average can move only at an unequal pair -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

noncomputable def cost (d i : ℕ) : ℝ := if rokickiDigit i ≠ rokickiDigit (i+d) then 1 else 0

private noncomputable def potential (d i : ℕ) :=
  if 0 ≤ step d i then smooth d i else -smooth d i

private theorem potential_le (d i : ℕ) : |potential d i| = |smooth d i| := by
  unfold potential
  split <;> simp

private theorem step_stable (d i : ℕ) (h : rokickiDigit i = rokickiDigit (i+d)) :
    step d (i+1) = step d i := by
  have he : raceSign i = raceSign (i+d) := by
    unfold rokickiDigit at h
    unfold raceSign oddPrime
    split_ifs at * <;> rfl
  rw [step_eq,step_eq,show i+1+d = i+d+1 by omega,lead_step,lead_step,he]
  ring

private theorem point (d i : ℕ) {E : ℝ} (h : |smooth d (i+1)| ≤ E) :
    |step d i| ≤ potential d (i+1) - potential d i + 2*E*cost d i := by
  have ha := abs_le.mp h
  have hb := abs_le.mp ((potential_le d (i+1)).le.trans h)
  have ht : step d i = smooth d (i+1) - smooth d i := rfl
  by_cases he : rokickiDigit i = rokickiDigit (i+d)
  · simp only [potential,step_stable d i he,cost,ne_eq,he,not_true_eq_false,if_false,mul_zero,add_zero]
    split
    · rename_i hp
      rw [abs_of_nonneg hp,ht]
    · rename_i hp
      rw [abs_of_neg (lt_of_not_ge hp),ht]
      exact le_of_eq (by ring)
  rw [cost,if_pos he,mul_one]
  by_cases hs : 0 ≤ step d i
  · rw [abs_of_nonneg hs,show potential d i = smooth d i from if_pos hs]
    linarith only [ha,hb,ht]
  rw [abs_of_neg (lt_of_not_ge hs),show potential d i = -smooth d i from if_neg hs]
  linarith only [ha,hb,ht]

theorem variation {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) {E : ℝ}
    (h : ∀ i ≤ 3*n, |lead i| ≤ E) :
    ∑ i ∈ Ico n (2*n), |step d i| ≤ 2*E*(1 + ∑ i ∈ Ico n (2*n), cost d i) := by
  have hs (i : ℕ) (hi : i ≤ 2*n) : |smooth d i| ≤ E :=
    smooth_le hd (fun j hj ↦ h _ (by omega))
  have hu := sum_le_sum (s := Ico n (2*n)) fun i hi ↦
    point d i (hs (i+1) (mem_Ico.mp hi).2)
  rw [sum_add_distrib,sum_Ico_sub (potential d) (by omega : n ≤ 2*n),← mul_sum] at hu
  have h₁ := abs_le.mp ((potential_le d n).le.trans (hs n (by omega)))
  have h₂ := abs_le.mp ((potential_le d (2*n)).le.trans (hs _ le_rfl))
  linarith only [hu,h₁,h₂]

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.variation
