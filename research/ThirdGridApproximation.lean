/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GridApproximation
import RokickiConstantPNT.OddPeriodApproximation

/-! # Approximation on the grid with odd factor three -/

open Real Filter Topology

namespace RokickiConstant

/-- An adjacent equal pair separates a binary expansion from every nonintegral third
after rescaling at the position of that pair. -/
theorem third_grid_bound_of_equal_pair {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) {N s : ℕ}
    (heq : d (N + s) = d (N + s + 1)) {a : ℤ} (ha : ¬3 ∣ a) :
    1 / (12 * 2 ^ (N + s)) ≤
      |(∑' k, (d k : ℝ) / 2 ^ (k + 1)) - a / (3 * 2 ^ N)| := by
  let M := N + s
  let u := binaryTail d M
  obtain ⟨b, hb⟩ := exists_two_pow_mul_tsum_sub_binaryTail_eq_intCast hd M
  let k : ℤ := 2 ^ s * a - 3 * b
  have hnd : ¬(3 : ℤ) ∣ k := by
    intro hk
    have hdiv : (3 : ℤ) ∣ 2 ^ s * a := by
      dsimp [k] at hk
      exact (dvd_sub_left (dvd_mul_right _ _)).mp hk
    exact ha (((Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (3 : ℤ)).dvd_mul.mp hdiv).resolve_left
      (fun h ↦ (by decide : ¬(3 : ℤ) ∣ 2) ((Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (3 : ℤ)).dvd_of_dvd_pow h)))
  have h0 : k ≠ 0 := by rintro he; exact hnd (he ▸ dvd_zero _)
  have h3 : k ≠ 3 := by rintro he; exact hnd (he ▸ dvd_refl _)
  have he : 2 * u - d M = binaryTail d (M + 1) := (binaryTail_succ hd M).symm
  have he' := binaryTail_succ hd (M + 1)
  have hu := binaryTail_mem_Icc hd (M + 1 + 1)
  change d M = d (M + 1) at heq
  rw [← heq] at he'
  have hunit := binaryTail_mem_Icc hd M
  change 0 ≤ u ∧ u ≤ 1 at hunit
  have hpair : u ≤ 1 / 4 ∨ 3 / 4 ≤ u := by
    rcases (show d M = 0 ∨ d M = 1 by have := hd M; omega) with h | h
    · left; rw [h] at he he'; norm_num at he he'; linarith [hu.2]
    · right; rw [h] at he he'; norm_num at he he'; linarith [hu.1]
  have hsep : 1 / 12 ≤ |u - (k : ℝ) / 3| := by
    rcases hpair with h | h
    · rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with hk | hk
      · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
        linarith [le_abs_self (u - (k : ℝ) / 3)]
      · have h' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [neg_le_abs (u - (k : ℝ) / 3)]
    · rcases (show k ≤ 2 ∨ 4 ≤ k by omega) with hk | hk
      · have h' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        linarith [le_abs_self (u - (k : ℝ) / 3)]
      · have h' : (4 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [neg_le_abs (u - (k : ℝ) / 3)]
  have hscale : (∑' k, (d k : ℝ) / 2 ^ (k + 1)) - a / (3 * 2 ^ N) =
      (u - (k : ℝ) / 3) / 2 ^ M := by
    apply (eq_div_iff (by positivity)).2
    change 2 ^ M * _ - u = b at hb
    dsimp [k]
    push_cast
    rw [← hb, sub_mul, show M = N + s by rfl, pow_add]
    field_simp
    ring
  rw [hscale, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ M)]
  rw [← div_div]
  exact div_le_div_of_nonneg_right hsep (by positivity)

private theorem grid_dist_scale (x : ℝ) (a : ℤ) {D : ℝ} (hD : 0 < D) :
    |x - a / D| = |D * x - a| / D := by
  rw [← abs_of_pos hD, ← abs_div]
  congr 1
  rw [abs_of_pos hD]
  field_simp

/-- Sublinear waiting for either equal pair is sufficient for the full nearest-third-grid
root limit of Rokicki's constant. Dyadic numerators use its established dyadic limit. -/
theorem tendsto_third_grid_error_of_nearby_equal_pairs {W : ℕ → ℕ}
    (hW : Tendsto (fun N : ℕ ↦ (W N : ℝ) / N) atTop (𝓝 0))
    (hpairs : ∀ᶠ N in atTop, ∃ s ≤ W N,
      rokickiDigit (N + s) = rokickiDigit (N + s + 1)) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant -
      round (3 * 2 ^ N * rokickiConstant) / (3 * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  let x := rokickiConstant
  let D := fun N : ℕ ↦ |x - round (2 ^ N * x) / 2 ^ N|
  have hdy : Tendsto (fun N : ℕ ↦ D N ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
    simpa [D, x] using PNT.tendsto_abs_rokickiConstant_sub_round_div_mul_two_pow_rpow_inv
      (q := 1) (m := 1) (by decide) (by decide)
  have hratio : Tendsto (fun N : ℕ ↦ ((N + W N : ℕ) : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
    refine (show Tendsto (fun N : ℕ ↦ 1 + (W N : ℝ) / N) atTop (𝓝 1) from
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hW)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp
  have hc := (tendsto_const_nhds (x := (1 / 12 : ℝ))).rpow tendsto_inv_atTop_nhds_zero_nat
    (Or.inl (by norm_num))
  have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).rpow hratio (Or.inl (by norm_num))
  have hl : Tendsto (fun N : ℕ ↦ (1 / (12 * 2 ^ (N + W N)) : ℝ) ^ ((N : ℝ)⁻¹))
      atTop (𝓝 (1 / 2)) := by
    rw [Real.rpow_zero] at hc
    rw [Real.rpow_one] at ht
    refine (show Tendsto _ _ (𝓝 (1 / 2 : ℝ)) from (by simpa only [one_mul] using hc.mul ht)).congr ?_
    intro N
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [div_pow, one_pow]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdy.min hl) hdy
  · filter_upwards [hpairs] with N hpair
    let a := round (3 * 2 ^ N * x)
    change min _ _ ≤ |x - a / (3 * 2 ^ N)| ^ ((N : ℝ)⁻¹)
    rcases em ((3 : ℤ) ∣ a) with ⟨b, hb⟩ | ha
    · apply min_le_of_left_le
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
      rw [show (a : ℝ) / (3 * 2 ^ N) = b / 2 ^ N by rw [hb]; push_cast; ring]
      rw [grid_dist_scale _ _ (by positivity), grid_dist_scale _ b (by positivity)]
      exact div_le_div_of_nonneg_right (round_le _ _) (by positivity)
    · apply min_le_of_right_le
      obtain ⟨s, hs, he⟩ := hpair
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply le_trans _ (third_grid_bound_of_equal_pair rokickiDigit_le_one he ha)
      rw [← mul_inv_rev, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hs N))
        (by norm_num)
  · filter_upwards with N
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    unfold D
    rw [grid_dist_scale _ _ (by positivity), grid_dist_scale _ _ (by positivity)]
    have h := round_le (3 * 2 ^ N * x) (3 * round (2 ^ N * x))
    push_cast at h
    rw [show 3 * 2 ^ N * x - 3 * ↑(round (2 ^ N * x)) =
      3 * (2 ^ N * x - ↑(round (2 ^ N * x))) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
      change _ ≤ _ at h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ 2 ^ N by positivity)])

/-- A prefix of alternating transitions keeps the shifted binary tail close to its
corresponding nonintegral third. -/
theorem abs_tail_sub_third_of_alternating {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (N L : ℕ)
    (ha : ∀ j < L, d (N + j) ≠ d (N + j + 1)) :
    |binaryTail d N - (1 + d N) / 3| ≤ 1 / 2 ^ L := by
  let e := fun i ↦ binaryTail d i - (1 + d i) / 3
  have he : e (N + L) = 2 ^ L * e N := by
    induction L with
    | zero => simp
    | succ L ih =>
      have hsum : d (N + L) + d (N + L + 1) = 1 := by
        have := hd (N + L)
        have := hd (N + L + 1)
        have := ha L (Nat.lt_succ_self L)
        omega
      have hs : (d (N + L) : ℝ) + d (N + L + 1) = 1 := by exact_mod_cast hsum
      rw [pow_succ, mul_right_comm, ← ih (fun j hj ↦ ha j (by omega)), Nat.add_succ]
      dsimp [e]
      rw [binaryTail_succ hd (N + L)]
      linarith
  have hb : |e (N + L)| ≤ 1 := by
    have hu := binaryTail_mem_Icc hd (N + L)
    have hv : (d (N + L) : ℝ) ≤ 1 := by exact_mod_cast hd _
    have h0 : (0 : ℝ) ≤ d (N + L) := by positivity
    dsimp [e]
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ L)] at hb
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hb)

/-- A run of `L` alternating transitions supplies an explicit third-grid approximation. -/
theorem third_grid_error_le_of_alternating (N L : ℕ)
    (ha : ∀ j < L, rokickiDigit (N + j) ≠ rokickiDigit (N + j + 1)) :
    |rokickiConstant - round (3 * 2 ^ N * rokickiConstant) / (3 * 2 ^ N)| ≤
      (1 / 2 : ℝ) ^ (N + L) := by
  obtain ⟨b, hb⟩ := exists_two_pow_mul_tsum_sub_binaryTail_eq_intCast rokickiDigit_le_one N
  change 2 ^ N * rokickiConstant - binaryTail rokickiDigit N = b at hb
  let a : ℤ := 3 * b + 1 + rokickiDigit N
  have he : 3 * 2 ^ N * rokickiConstant - (a : ℝ) =
      3 * (binaryTail rokickiDigit N - (1 + rokickiDigit N) / 3) := by
    dsimp [a]
    push_cast
    linarith
  rw [grid_dist_scale _ _ (by positivity), div_le_iff₀ (by positivity)]
  apply (round_le _ a).trans
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_pow, one_pow, pow_add]
  have hu := abs_tail_sub_third_of_alternating rokickiDigit_le_one N L ha
  convert mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 3) using 1
  field_simp

/-- Every late relative window must contain an equal pair if the third-grid root limit holds. -/
theorem nearby_equal_pairs_of_tendsto_third_grid_error
    (hlim : Tendsto (fun N : ℕ ↦ |rokickiConstant -
      round (3 * 2 ^ N * rokickiConstant) / (3 * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ s : ℕ, (s : ℝ) ≤ ε * N ∧
      rokickiDigit (N + s) = rokickiDigit (N + s + 1) := by
  have hcut : (1 / 2 : ℝ) ^ (1 + ε) < 1 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num) (show (1 : ℝ) < 1 + ε by linarith)
  filter_upwards [(tendsto_order.mp hlim).1 _ hcut, eventually_ge_atTop 1] with N hnear hN
  by_contra! hno
  let L := ⌊ε * N⌋₊ + 1
  have ha : ∀ j < L, rokickiDigit (N + j) ≠ rokickiDigit (N + j + 1) := by
    intro j hj
    exact hno j ((Nat.cast_le.mpr (show j ≤ ⌊ε * N⌋₊ by omega)).trans
      (Nat.floor_le (by positivity)))
  have hb := Real.rpow_le_rpow (abs_nonneg _) (third_grid_error_le_of_alternating N L ha)
    (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
  rw [← Real.rpow_natCast (1 / 2 : ℝ) (N + L), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : ε * N < (L : ℝ) := by simpa [L] using Nat.lt_floor_add_one (ε * N)
  have hr : 1 + ε ≤ ((N + L : ℕ) : ℝ) * (N : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hn]
    push_cast
    linarith
  exact hnear.not_ge (hb.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr))

private theorem exists_equal_pair (N : ℕ) :
    ∃ s, rokickiDigit (N + s) = rokickiDigit (N + s + 1) := by
  by_contra! h
  apply not_eventuallyPeriodic_rokickiDigit (p := 2) (by decide)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h₀ := h (n - N)
  have h₁ := h (n + 1 - N)
  rw [Nat.add_sub_of_le hn] at h₀
  rw [Nat.add_sub_of_le (show N ≤ n + 1 by omega)] at h₁
  have := rokickiDigit_le_one n
  have := rokickiDigit_le_one (n + 1)
  have := rokickiDigit_le_one (n + 2)
  change rokickiDigit (n + 1) ≠ rokickiDigit (n + 2) at h₁
  omega

/-- Number of alternating transitions at index `N` before the first equal adjacent pair. -/
noncomputable def alternatingRunLength (N : ℕ) : ℕ :=
  Nat.find (exists_equal_pair N)

/-- The nearest error on the third grid has root limit one half exactly when the initial
alternating run has sublinear length as the starting index tends to infinity. -/
theorem tendsto_third_grid_error_iff_alternatingRunLength :
    Tendsto (fun N : ℕ ↦ |rokickiConstant -
      round (3 * 2 ^ N * rokickiConstant) / (3 * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) ↔
    Tendsto (fun N : ℕ ↦ (alternatingRunLength N : ℝ) / N) atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun N ↦ ha.trans_le (by positivity), ?_⟩
    intro b hb
    filter_upwards [nearby_equal_pairs_of_tendsto_third_grid_error h (half_pos hb),
      eventually_ge_atTop 1] with N ⟨s, hs, he⟩ hN
    have hle : (alternatingRunLength N : ℝ) ≤ s := by
      exact_mod_cast (Nat.find_min' (exists_equal_pair N) he)
    have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact ((div_le_iff₀ hn).mpr (hle.trans hs)).trans_lt (half_lt_self hb)
  · intro h
    apply tendsto_third_grid_error_of_nearby_equal_pairs h
    exact Eventually.of_forall fun N ↦
      ⟨alternatingRunLength N, le_rfl, Nat.find_spec (exists_equal_pair N)⟩

end RokickiConstant

#print axioms RokickiConstant.tendsto_third_grid_error_iff_alternatingRunLength
