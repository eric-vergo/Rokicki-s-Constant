/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets

/-! # A periodic model has small discrepancy about its own mean -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template

private theorem centered {n P : ℕ} {s : ℕ → ℝ} (hp : 0 < P) (hs : ∀ i, |s i| ≤ 1)
    (hr : ∀ i ≥ n, s (i+P) = s i) :
    ∃ m : ℝ, |m| ≤ 1 ∧ ∀ a b : ℕ, n ≤ a → a ≤ b →
      |∑ i ∈ Ico a b, (s i - m)| ≤ 4*P := by
  let m := (∑ i ∈ range P, s (n+i)) / (P:ℝ)
  have hm : |m| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < P),div_le_iff₀ (by positivity),one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_card_nsmul (range P) (fun i ↦ |s (n+i)|) 1 (fun i _ ↦ hs _)
  have hz : ∑ i ∈ range P, (s (n+i) - m) = 0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_eq_zero]
    exact (mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0)).symm
  have hb (k : ℕ) : |∑ i ∈ range k, (s (n+i) - m)| ≤ 2*P := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : P ≤ k
      · conv_lhs => rw [show k = P + (k-P) by omega, sum_range_add, hz, zero_add]
        have h (i : ℕ) : s (n+(P+i)) = s (n+i) := by
          rw [show n+(P+i) = n+i+P by omega, hr _ (by omega)]
        simp_rw [h]
        exact ih _ (by omega)
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ 2 (fun i _ ↦ ?_)).trans ?_
        · exact (abs_sub _ _).trans (by linarith only [hm, hs (n+i)])
        rw [card_range,nsmul_eq_mul,mul_comm]
        gcongr
        omega
  refine ⟨m,hm,fun a b ha hab ↦ ?_⟩
  rw [show ∑ i ∈ Ico a b, (s i - m) = (∑ i ∈ Ico n b, (s i - m)) - ∑ i ∈ Ico n a, (s i - m) by
    rw [← sum_Ico_consecutive (fun i ↦ s i - m) ha hab, add_sub_cancel_left]]
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  exact (abs_sub _ _).trans (by linarith only [hb (b-n),hb (a-n)])

private theorem model {n P : ℕ} (w : ℕ → ℕ) (hp : 0 < P) (hw : ∀ i, w i ≤ 1)
    (hr : ∀ i ≥ n, w (i+P) = w i) :
    ∃ m : ℝ, budget n P m (fun i ↦ if rokickiDigit i ≠ w i then 2 else 0) := by
  let s := fun i ↦ if w i = 0 then (1:ℝ) else -1
  have hs (i : ℕ) : |s i| ≤ 1 := by unfold s; split <;> norm_num
  have ht (i : ℕ) (hi : i ≥ n) : s (i+P) = s i := by simp [s,hr i hi]
  obtain ⟨m,hm,hc⟩ := centered hp hs ht
  refine ⟨m,hm,fun i ↦ by dsimp only; split <;> norm_num,fun a b ha hab _ ↦ ?_⟩
  have he (i : ℕ) : |raceSign i - s i| = (if rokickiDigit i ≠ w i then (2:ℝ) else 0) := by
    have hi := hw i
    unfold s raceSign rokickiDigit oddPrime
    rcases (show w i = 0 ∨ w i = 1 by omega) with h|h <;> rw [h] <;>
      split_ifs <;> norm_num <;> contradiction
  have hu := abs_sum_le_sum_abs (fun i ↦ raceSign i - s i) (Ico a b)
  simp_rw [he] at hu
  have hf (i : ℕ) : raceSign i - m = (s i - m) + (raceSign i - s i) := by ring
  simp_rw [hf, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hc a b ha hab) hu)

theorem periodicLaw_of_budget (h : budgetLaw) : periodicLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn P hp hP w hw hr
  obtain ⟨m,hm⟩ := model w hp hw hr
  have ht := hn P hp hP m _ hm
  rw [← sum_filter,sum_const,nsmul_eq_mul] at ht
  unfold errors
  linarith only [ht]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.periodicLaw_of_budget
