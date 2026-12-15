/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets

/-! # From local leads to equal pairs at a fixed rank lag -/

open Real Finset
namespace RokickiConstant.MarkedMoments

theorem lagCapLaw_proof : lagCapLaw := by
  intro s D M F d T hd hT hs
  rw [show T * s.card * d^2 = ∑ _i ∈ s, T * d^2 by
        rw [sum_const, nsmul_eq_mul]; ring,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hf,hm,hf'⟩ := hs i hi
  have hm' := (abs_nonneg _).trans hm
  rw [← sq_abs]
  rcases le_total (M i) T with h | h
  · have hh : |D i| ^ 2 ≤ d^2 + 2*T*F i := by
      rcases le_total (|D i|) d with h' | h'
      · nlinarith [abs_nonneg (D i)]
      nlinarith [mul_le_mul (show |D i| - d ≤ F i by linarith)
        (show |D i| + d ≤ 2*T by linarith) (by positivity) hf]
    nlinarith [mul_le_mul_of_nonneg_left hh hT.le, pow_nonneg hm' 3]
  · have hh := pow_le_pow_left₀ (abs_nonneg (D i)) hm 2
    nlinarith [mul_le_mul_of_nonneg_left hh hT.le, mul_le_mul_of_nonneg_right h (sq_nonneg (M i)),
      mul_nonneg hT.le (sq_nonneg d), mul_nonneg (sq_nonneg T) hf]

namespace Lag

/-- Indices of the sampled odd primes in the window ending at x. -/
noncomputable def window (n H x : ℕ) : Finset ℕ :=
  (Ico n (2*n)).filter fun i ↦ x ∈ Ico (oddPrime i) (oddPrime i + H)

/-- Charge a match whenever its first prime is in the window. -/
noncomputable def charge (n H d x : ℕ) : ℝ :=
  ∑ i ∈ Ico n (2*n-d),
    if i ∈ window n H x ∧ rokickiDigit i = rokickiDigit (i+d) then 1 else 0

theorem lead_eq (n H x : ℕ) :
    shellLead n H x = ∑ i ∈ window n H x, raceSign i := by
  rw [window, sum_filter, sum_Ico_eq_sum_range, show 2*n-n=n by omega]
  rfl

theorem window_interval {n H x : ℕ} (hs : (window n H x).Nonempty) :
    ∃ a b, n ≤ a ∧ a ≤ b ∧ b ≤ 2*n ∧ window n H x = Ico a b := by
  let s := window n H x
  let a := s.min' hs
  let b := s.max' hs
  obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ window n H x from min'_mem _ _)
  obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ window n H x from max'_mem _ _)
  have hab : a ≤ b := min'_le _ _ (max'_mem _ _)
  simp only [mem_Ico] at ha hb ha' hb'
  refine ⟨a,b+1,ha.1,by omega,by omega,?_⟩
  ext i
  constructor
  · intro hi
    exact mem_Ico.mpr ⟨min'_le _ _ hi,Nat.lt_succ_of_le (le_max' _ _ hi)⟩
  · intro hi
    obtain ⟨hi,hj⟩ := mem_Ico.mp hi
    have hp := oddPrime_strictMono.monotone hi
    have hq := oddPrime_strictMono.monotone (Nat.le_of_lt_succ hj)
    simp only [window, mem_filter, mem_Ico]
    omega

theorem raceSign_abs (i : ℕ) : |raceSign i| = 1 := by
  unfold raceSign
  split <;> norm_num

theorem abs_race_sum (s : Finset ℕ) : |∑ i ∈ s, raceSign i| ≤ s.card := by
  simpa [raceSign_abs] using abs_sum_le_sum_abs raceSign s

/-- Adding the lag-shifted sum leaves two boundary pieces of length d. -/
theorem add_shift {a b d : ℕ} (h : a+d ≤ b) :
    2 * (∑ i ∈ Ico a b, raceSign i) =
      (∑ i ∈ Ico a (a+d), raceSign i) + (∑ i ∈ Ico (b-d) b, raceSign i) +
      ∑ i ∈ Ico a (b-d), (raceSign i + raceSign (i+d)) := by
  rw [sum_add_distrib, sum_Ico_add' raceSign a (b-d) d, Nat.sub_add_cancel (by omega)]
  linarith only [sum_Ico_consecutive raceSign (by omega : a ≤ b-d) (by omega : b-d ≤ b),
    sum_Ico_consecutive raceSign (by omega : a ≤ a+d) h]

theorem sign_pair (i j : ℕ) :
    |raceSign i + raceSign j| = 2 * (if rokickiDigit i = rokickiDigit j then 1 else 0 : ℝ) := by
  unfold raceSign rokickiDigit oddPrime
  split_ifs <;> norm_num <;> contradiction

theorem lead_bound (n H d x : ℕ) :
    |shellLead n H x| ≤ d + charge n H d x := by
  have hc : 0 ≤ charge n H d x := by unfold charge; positivity
  rw [lead_eq]
  by_cases h : (window n H x).card ≤ d
  · exact (abs_race_sum _).trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right hc))
  obtain ⟨a,b,ha,hab,hb,hs⟩ := window_interval
    (card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge h)))
  rw [hs,Nat.card_Ico] at h
  have hd : a+d ≤ b := by omega
  have hc' : ∑ i ∈ Ico a (b-d), (if rokickiDigit i = rokickiDigit (i+d) then 1 else 0 : ℝ) ≤
      charge n H d x := by
    refine le_trans (b := ∑ i ∈ Ico a (b-d),
      if i ∈ window n H x ∧ rokickiDigit i = rokickiDigit (i+d) then (1:ℝ) else 0) ?_ ?_
    · refine le_of_eq (sum_congr rfl fun i hi ↦ ?_)
      have hw : i ∈ window n H x := by rw [hs]; simp only [mem_Ico] at *; omega
      simp [hw]
    · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha (Nat.sub_le_sub_right hb d))
        (fun _ _ _ ↦ by split <;> norm_num)
  have h₁ : |∑ i ∈ Ico a (a+d), raceSign i| ≤ d := by
    simpa using abs_race_sum (Ico a (a+d))
  have h₂ : |∑ i ∈ Ico (b-d) b, raceSign i| ≤ d := by
    simpa [show b - (b-d) = d by omega] using abs_race_sum (Ico (b-d) b)
  have h₃ := abs_sum_le_sum_abs (fun i ↦ raceSign i + raceSign (i+d)) (Ico a (b-d))
  simp_rw [sign_pair, ← mul_sum] at h₃
  rw [hs]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [show (2:ℝ) * |∑ i ∈ Ico a b, raceSign i| = |2 * ∑ i ∈ Ico a b, raceSign i| by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)], add_shift hd]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans (by linarith)

end Lag
end RokickiConstant.MarkedMoments
