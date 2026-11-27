/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GeneratingSeries
import RokickiConstant.General.Landau
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Restrictions on dilation identities of the generating series -/

open Filter Finset Topology Real

namespace RokickiConstant

/-- There are infinitely many consecutive odd prime pairs both congruent to three modulo four.
This proof uses the one-sided oscillation of the prime race. -/
theorem frequently_rokickiDigit_one_one :
    ∃ᶠ n : ℕ in atTop, rokickiDigit n = 1 ∧ rokickiDigit (n + 1) = 1 := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  let S (n : ℕ) := ∑ k ∈ range n, (1 - 2 * (rokickiDigit k : ℝ))
  have hbound (n : ℕ) (hn : N ≤ n) :
      S N - rokickiDigit N ≤ S n - rokickiDigit n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      have hb : rokickiDigit n + rokickiDigit (n + 1) ≤ 1 := by
        have := hN n hn
        have := rokickiDigit_le_one n
        have := rokickiDigit_le_one (n + 1)
        omega
      have hb' : (rokickiDigit n : ℝ) + rokickiDigit (n + 1) ≤ 1 := by exact_mod_cast hb
      simp only [S, sum_range_succ]
      linarith
  have hsmall := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim := hsmall.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      log n / (n : ℝ) ^ (1 / 2 : ℝ) < 1 / (|S N - rokickiDigit N| + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn, h₁, hnN, hn2⟩ := ((frequently_card_rokickiDigit_one_sub_card_zero_gt
    (A := 1) (by norm_num) 1).and_eventually
      (hlarge.and ((eventually_ge_atTop N).and (eventually_ge_atTop 2)))).exists
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hbig : |S N - rokickiDigit N| + 1 < (n : ℝ) ^ (1 / 2 : ℝ) / log n := by
    rw [div_lt_div_iff₀ hp (by positivity)] at h₁
    apply (lt_div_iff₀ hl).mpr
    linarith [mul_comm (log n) (|S N - rokickiDigit N| + 1)]
  simp only [one_mul, Real.rpow_one] at hn
  have hs : S n = _ := sum_one_sub_two_mul_rokickiDigit n
  have hnonneg : (0 : ℝ) ≤ rokickiDigit n := by positivity
  linarith [hbound n hnN, neg_le_abs (S N - rokickiDigit N)]

/-- The series cannot be a polynomial plus a series in `z ^ d` for any `d ≥ 2`. In particular
this excludes every scalar first-order relation `F(z) = P(z) + c F(z ^ d)`. -/
theorem digitSeriesCoeff_ne_polynomial_add_expand (P : Polynomial ℂ) (d : ℕ) (hd : 2 ≤ d)
    (G : PowerSeries ℂ) :
    PowerSeries.mk (fun n ↦ (digitSeriesCoeff n : ℂ)) ≠
      (P : PowerSeries ℂ) + PowerSeries.expand d (by omega) G := by
  intro h
  obtain ⟨n, ⟨hn, hn'⟩, hdeg⟩ :=
    (frequently_rokickiDigit_one_one.and_eventually (eventually_ge_atTop P.natDegree)).exists
  have hdvd (k : ℕ) (hk : P.natDegree < k) (hbit : digitSeriesCoeff k = 1) : d ∣ k := by
    by_contra hnot
    have he := congrArg (PowerSeries.coeff (R := ℂ) k) h
    simp [hbit, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ hnot] at he
  have h₁ := hdvd (n + 1) (by omega) hn
  have h₂ := hdvd (n + 1 + 1) (by omega) hn'
  have := (Nat.dvd_add_right h₁).mp h₂
  have := Nat.le_of_dvd Nat.zero_lt_one this
  omega

end RokickiConstant
