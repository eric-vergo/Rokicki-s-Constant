/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DuplicateRaceSquare

/-! # From a one-sided test on duplicated signs to an ordinary gap coefficient -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

theorem log_steps : Tendsto (fun N : ℕ ↦ Nat.log 2 N + 1) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [eventually_ge_atTop (2^m)] with N hn
  have hp := (Nat.two_pow_pos m).trans_le hn
  exact le_trans ((Nat.le_log_iff_pow_le (by decide) hp.ne').2 hn) (Nat.le_succ _)

theorem remove_weight (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1) {K B N : ℕ} (hk : K ≤ N)
    (hb : 0 < B) (hp : 0 < N) (hg : oddPrime N ≤ 32 * N * (Nat.log 2 N + 1)) :
    |(∑ m ∈ range N, f m) / N -
      (∑ m ∈ range (N-K), (overlap (width B N) m (m+K) : ℝ) * f m) /
        (width B N * (N:ℝ))| ≤ 32 * K / (B:ℝ) + K / (N:ℝ) := by
  let H := width B N
  have hh : 0 < (H:ℝ) := by unfold H width; positivity
  have hw := weighted_error f hf K H N hk
  have hguard : (oddPrime N : ℝ) * B ≤ 32 * N * H := by
    have : (oddPrime N : ℝ) ≤ 32 * N * (Nat.log 2 N + 1 : ℝ) := by exact_mod_cast hg
    refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg B)).trans_eq ?_
    unfold H width
    push_cast
    ring
  rw [show (∑ m ∈ range N, f m) / N =
    H * (∑ m ∈ range N, f m) / (H * (N : ℝ)) by field_simp,
    ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (H : ℝ) * N), div_le_iff₀ (by positivity)]
  refine hw.trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_left hguard (Nat.cast_nonneg K)]

private theorem score_shift (J : Finset ℕ) (D M : ℕ) (hm : 0 < M) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, score J D M m 0) / N -
      bias (delta digits) J N) atTop (𝓝 0) := by
  let f := character (delta digits) J
  have shift_limit (i : ℕ) : Tendsto (fun N : ℕ ↦
      ((∑ m ∈ range N, f (m+D*i)) - ∑ m ∈ range N, f m) / N) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (2 * (D*i : ℕ) : ℝ)
    apply squeeze_zero_norm' _ h
    filter_upwards with N
    have hb (n : ℕ) : |∑ m ∈ range (D*i), f (n+m)| ≤ (D*i : ℕ) :=
      (abs_sum_le_sum_abs _ _).trans_eq (by simp [f,abs_character])
    have he := (sum_range_add f (D*i) N).symm.trans
      (by rw [Nat.add_comm (D*i) N, sum_range_add f N (D*i)])
    simp_rw [Nat.add_comm (D*i)] at he
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h0 := hb 0
    simp only [Nat.zero_add] at h0
    rw [show (∑ m ∈ range N, f (m+D*i)) - ∑ m ∈ range N, f m =
      (∑ m ∈ range (D*i), f (N+m)) - ∑ m ∈ range (D*i), f m by linarith]
    exact (abs_sub _ _).trans (by linarith [hb N])
  have ht := (tendsto_finsetSum (range M) (fun i _ ↦ shift_limit i)).div_const (M:ℝ)
  simp only [sum_const_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards with N
  have e (m i) : marked J (m+D*i) * marked J (m+(0+1)+D*i) = f (m+D*i) := by
    rw [show m+(0+1)+D*i=m+D*i+1 by omega, adjacent]
  simp only [score,e, ← sum_div, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul]
  rw [sum_comm]
  change _ = _ - (∑ m ∈ range N, f m) / N
  field_simp

private theorem square_le (J : Finset ℕ) (D M N : ℕ) (hn : 0 < N) :
    ((∑ m ∈ range N, score J D M m 0) / N) ^ 2 ≤
      (∑ m ∈ range N, score J D M m 0 ^ 2) / N := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun m ↦ score J D M m 0)
  rw [card_range] at h
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)).trans_eq (by ring)

/-- A single average over all ordered pairs of shifts suffices. -/
theorem normal_of_average
    (tests : ∀ J : Finset ℕ, J.Nonempty → ∀ K : ℕ,
      ∃ (B : ℕ → ℕ) (D : ℕ) (t : ℝ), 1/3 ≤ t ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ N in atTop,
        K ≤ B N ∧ tally J D M (width (B N) N) N t ≤ ε) :
    rokickiConstant.IsNormal 2 := by
  rw [normal_digits, ← normal_delta_iff, normal_iff_bias]
  intro J hj
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε^2/64
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat 32).eventually (gt_mem_nhds hd))).exists
  obtain ⟨B,D,t,ht,hu⟩ := tests J hj K
  obtain ⟨M,hm,hc⟩ := ((eventually_gt_atTop 0).and (hu δ hd)).exists
  filter_upwards [hc, guard_le, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.mp (score_shift J D M hm) (ε/2) (by positivity)]
    with N ⟨hb,hc⟩ hg hn hn' hs
  let H := width (B N) N
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ha := (first_le J D M H N t ht'.le hn).trans hc
  have hw := remove_weight (fun m ↦ score J D M m 0 ^ 2) (fun m ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((score_bound J D M m 0).trans_eq (abs_one.symm))).trans_eq (one_pow _))
    (K:=1) hn (hk.trans_le hb) hn hg
  have hB : 32 / (B N : ℝ) ≤ 32 / K :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hb)
  have hh := square_le J D M N hn
  have ha' := (le_div_iff₀ ht').mpr ((mul_comm ..).trans_le ha)
  have ha'' : δ / t ≤ 3 * δ := by
    rw [div_le_iff₀ ht']
    nlinarith
  simp only [Nat.cast_one, mul_one] at hw
  have hu' : |(∑ m ∈ range N, score J D M m 0) / N| < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    unfold H at ha'
    have h₁ := ha'.trans ha''
    have h₂ := (abs_le.mp hw).2
    change 32 / (K:ℝ) < δ at hk'
    change 1 / (N:ℝ) < δ at hn'
    unfold δ at *
    linarith
  rw [Real.dist_eq, sub_zero] at hs ⊢
  have hu'' := abs_sub ((∑ m ∈ range N, score J D M m 0) / N)
    (((∑ m ∈ range N, score J D M m 0) / N) - bias (delta digits) J N)
  rw [sub_sub_cancel] at hu''
  linarith

/-- The width is at least any requested multiple of log N. Only the rank weights
and the bound on the unmarked sum depend on the particular test. -/
theorem normal_of_tests
    (tests : ∀ J : Finset ℕ, J.Nonempty → ∀ K : ℕ,
      ∃ (B : ℕ → ℕ) (D : ℕ) (t C : ℝ), 1/3 ≤ t ∧
      (∀ᶠ N in atTop, K ≤ B N ∧ offDiag (fun _ ↦ 1) (width (B N) N) N t ≤ C) ∧
      ∀ i j : ℕ, i ≠ j → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        offDiag (duplicate J D i j) (width (B N) N) N t ≤ ε) :
    rokickiConstant.IsNormal 2 := by
  apply normal_of_average
  intro J hj K
  obtain ⟨B,D,t,C,ht,hc,hu⟩ := tests J hj K
  refine ⟨B,D,t,ht,?_⟩
  intro ε he
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hd)] with M hm hm'
  have hf : ∀ᶠ N in atTop, ∀ i ∈ range M, ∀ j ∈ range M, i ≠ j →
      offDiag (duplicate J D i j) (width (B N) N) N t ≤ δ := by
    apply (Finset.eventually_all _).mpr
    intro i _
    apply (Finset.eventually_all _).mpr
    intro j _
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
    · exact (hu i j h δ hd).mono fun _ hh _ ↦ hh
  filter_upwards [hf,hc] with N hf ⟨hb,hc⟩
  refine ⟨hb,(tally_le J hm hd.le hc hf).trans ?_⟩
  change C / M < δ at hm'
  unfold δ at *
  linarith

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.normal_of_tests
