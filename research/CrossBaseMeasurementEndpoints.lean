/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseMeasurementGapTargets
import research.CrossBaseBiasBinaryGap

/-! # The nearest dyadic endpoints among actual prefix competitors -/

open Filter Real Finset Topology

namespace RokickiConstant.CrossBase

private theorem real_grid_min {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    min u (1-u) ≤ |u-k| ∧ (|u-k| ≤ 1/2 → min u (1-u) = |u-k|) := by
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith [hu.1])]
    refine ⟨(min_le_left _ _).trans (by linarith),fun h ↦ ?_⟩
    have he : k = 0 := by
      by_contra! he
      have : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [hu.1]
    subst k
    simp only [Int.cast_zero,sub_zero] at h ⊢
    exact min_eq_left (by linarith)
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonpos (by linarith [hu.2])]
    refine ⟨(min_le_right _ _).trans (by linarith),fun h ↦ ?_⟩
    have he : k = 1 := by
      by_contra! he
      have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith [hu.2]
    subst k
    simp only [Int.cast_one,neg_sub] at h ⊢
    exact min_eq_right (by linarith)

private theorem optimal_grid_error (N : ℕ) (a : ℤ) :
    PNT.optimalError N ≤ |rokickiConstant-a/2^N| ∧
      (|rokickiConstant-a/2^N| ≤ (1/2:ℝ)^(N+1) → PNT.optimalError N = |rokickiConstant-a/2^N|) := by
  let P := ∑ j ∈ range N, rokickiDigit j * 2^(N-1-j)
  have hp := two_pow_mul_tsum_eq rokickiDigit_le_one N
  change (2:ℝ)^N * rokickiConstant = (P:ℝ)+binaryTail rokickiDigit N at hp
  have hq : (0:ℝ) < 2^N := by positivity
  let k : ℤ := a-P
  have he : (2:ℝ)^N * (rokickiConstant-a/2^N) = binaryTail rokickiDigit N - k := by
    dsimp [k]
    push_cast
    rw [mul_sub, mul_comm ((2 : ℝ) ^ N) ((a : ℝ) / 2 ^ N), div_mul_cancel₀ _ hq.ne', hp]
    ring
  have hab := congrArg abs he
  rw [abs_mul,abs_of_pos hq] at hab
  have H := real_grid_min (binaryTail_rokickiDigit_mem_Ioo N) k
  unfold PNT.optimalError
  rw [one_div_pow,mul_comm,← div_eq_mul_one_div]
  constructor
  · apply (div_le_iff₀ hq).mpr; rw [mul_comm,hab]; exact H.1
  · intro h
    apply (div_eq_iff hq.ne').mpr
    rw [mul_comm,hab]
    apply H.2
    rw [← hab]
    rw [pow_succ, one_div_pow] at h
    calc
      _ ≤ (2:ℝ)^N*(1/2^N*(1/2)) := mul_le_mul_of_nonneg_left h hq.le
      _ = _ := by field_simp

theorem optimalError_pos (N : ℕ) : 0 < PNT.optimalError N := by
  have h := binaryTail_rokickiDigit_mem_Ioo N
  exact mul_pos (by positivity) (lt_min h.1 (sub_pos.mpr h.2))

theorem optimalError_tendsto_zero : Tendsto PNT.optimalError atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun N ↦ (optimalError_pos N).le)
  intro N
  apply mul_le_of_le_one_right (by positivity)
  exact (min_le_left _ _).trans (binaryTail_mem_Icc rokickiDigit_le_one N).2

/-- Every binary competitor differing before N costs at least the original optimal
prediction error in binary reading, irrespective of its chosen tail representation. -/
theorem optimalError_le_competing_binary {N : ℕ} {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (hn : ∃ j < N, d j ≠ rokickiDigit j) :
    PNT.optimalError N ≤ |binaryTail d 0-rokickiConstant| := by
  obtain ⟨j,hj,hne⟩ := hn
  have hex : ∃ i, d i ≠ rokickiDigit i := ⟨j,hne⟩
  let m := Nat.find hex
  have hm : d m ≠ rokickiDigit m := Nat.find_spec hex
  have hmj : m ≤ j := Nat.find_min' hex hne
  obtain ⟨a,ha⟩ := dyadic_between_first_difference hd
    (fun i (hi:i<m) ↦ not_not.mp (Nat.find_min hex hi)) hm
  let t := N-(m+1)
  have hNt : N=(m+1)+t := by dsimp [t]; omega
  have he : ((a*2^t : ℤ):ℝ)/2^N = a/2^(m+1) := by
    push_cast; rw [hNt,pow_add]; field_simp
  exact ((optimal_grid_error N (a*2^t)).1.trans (by simpa only [he] using ha))

/-- The closer endpoint of the level-N binary cell is represented by a wrong word
with an arbitrarily late first difference once N is large. -/
theorem eventually_nearest_competitor (T : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∃ m ≥ T, m < N ∧ ∃ d : ℕ → ℕ, (∀ j, d j ≤ 1) ∧ (∀ j < m, d j = rokickiDigit j) ∧
      d m ≠ rokickiDigit m ∧ |binaryTail d 0-rokickiConstant| = PNT.optimalError N := by
  filter_upwards [eventually_run_predecessor T] with N hN
  obtain ⟨m,hTm,hmN,hm,hfull⟩ := hN
  obtain ⟨d,hd,hp,hn,ht,hgap⟩ := exists_binary_boundary_candidate_with_tail
    (hmN.trans (lt_primeRunEnd N)) (fun j hj hk ↦ (hfull j hj hk) ▸ hm.symm)
  refine ⟨m,hTm,hmN,d,hd,hp,hn,?_⟩
  have ht' : ∀ j, d (N+j) = rokickiDigit m := fun j ↦ by
    convert ht (N+j-(m+1)) using 2
    omega
  have hh : binaryTail d N = (rokickiDigit m:ℝ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one m) with he | he
    · rw [he,Nat.cast_zero]; exact (binaryTail_eq_zero_iff hd).mpr fun j ↦ (ht' j).trans he
    · rw [he,Nat.cast_one]; exact (binaryTail_eq_one_iff hd).mpr fun j ↦ (ht' j).trans he
  let P := ∑ j ∈ range N, d j * 2^(N-1-j)
  let a : ℤ := (P:ℤ)+rokickiDigit m
  have hx : binaryTail d 0 = (a:ℝ)/2^N := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm,binaryTail_zero,two_pow_mul_tsum_eq hd N,hh]
    dsimp [a,P]; push_cast; rfl
  have hg := hgap.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (lt_primeRunEnd N))
  rw [hx,abs_sub_comm] at hg ⊢
  exact ((optimal_grid_error N a).2 hg).symm

end RokickiConstant.CrossBase
