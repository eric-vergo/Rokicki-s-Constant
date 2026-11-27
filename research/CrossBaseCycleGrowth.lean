/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateralPredecessor
import research.CrossBaseBilateralCompression
import research.CrossBaseSparseCoding
import RokickiConstant.General.Automatic

/-! # Prefix growth along a cycle of periodic signed tail limits -/

open Filter Function Topology

namespace RokickiConstant.CrossBase

/-- A true side means that actual tails approach from above. -/
def OnSide (side : Bool) (x target : ℝ) : Prop := if side then target < x else x < target

/-- Periodic words linked by the signed sparse-to-binary operation, returning to zero
at each multiple of the cycle length. -/
structure SignedPrefixCycle (k H p : ℕ) (s : ℤ) (c : ℝ) where
  word : ℕ → ℕ → ℕ
  side : ℕ → Bool
  digits : ∀ t j, word t j ≤ 1
  periodic : ∀ t, Periodic (word t) H
  zeros : ∀ e, word (p * e) = fun _ ↦ 0
  side_zero : ∀ t, binaryTail (word t) 0 = 0 → side t = true
  side_one : ∀ t, binaryTail (word t) 0 = 1 → side t = false
  step : ∀ t, IntCongr (binaryTail (word (t + 1)) 0)
    (c + s * expansionTail (2 ^ k) (word t) 0)
  step_side : ∀ t, side (t + 1) = if 0 < s then side t else !(side t)

/-- Positive digit mean forbids a zero-returning signed cycle compatible with the
actual sparse-to-binary tail equations. -/
def cycleGrowthObstruction : Prop :=
  ∀ {d : ℕ → ℕ} {k H p : ℕ} {s : ℤ} {r : ℚ} {c δ : ℝ},
    (∀ j, d j ≤ 1) → 2 ≤ k → 0 < H → 0 < p → s ≠ 0 → 0 < δ →
    (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) →
    Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ) →
    (∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) →
    binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0 →
    SignedPrefixCycle k H p s c → False

private theorem periodic_binary_grid {w : ℕ → ℕ} {H : ℕ} (hw : ∀ j, w j ≤ 1)
    (hp : Periodic w H) (n : ℕ) : ∃ a : ℤ, (2 ^ H - 1) * binaryTail w n = a := by
  let f (j : ℕ) := w (n + j)
  have hf : Periodic f H := by intro j; simpa [f, Nat.add_assoc] using hp (n + j)
  obtain ⟨a, ha⟩ := binaryTail_grid_of_periodic (fun j ↦ hw (n + j)) hf
  have he : binaryTail f 0 = binaryTail w n := by simpa [f] using binaryTail_add_left w n 0
  exact ⟨a, by exact_mod_cast (he ▸ ha)⟩

private theorem grid_distance_half {H : ℕ} (hH : 0 < H) {x : ℝ}
    (h : ∃ a : ℤ, (2 ^ H - 1) * x = a) : 1 ≤ |x - 1 / 2| * 2 * (2 ^ H - 1) := by
  obtain ⟨a, ha⟩ := h
  let z : ℤ := 2 * a - (2 ^ H - 1)
  have hz : z ≠ 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    dsimp [z]
    rw [pow_succ]
    omega
  have hpos : (0 : ℝ) < 2 ^ H - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hH.ne')
  have he : (z : ℝ) = (x - 1 / 2) * 2 * (2 ^ H - 1) := by
    dsimp [z]
    push_cast
    linear_combination -2 * ha
  have habs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rwa [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpos] at habs

private theorem binary_head_of_close {f w : ℕ → ℕ} (hf : ∀ j, f j ≤ 1)
    (hw : ∀ j, w j ≤ 1) (n : ℕ)
    (h : |binaryTail f n - binaryTail w n| < |binaryTail w n - 1 / 2|) :
    f n = w n := by
  have hF := binaryTail_mem_Icc hf (n + 1)
  have hW := binaryTail_mem_Icc hw (n + 1)
  have hFn := binaryTail_succ hf n
  have hWn := binaryTail_succ hw n
  by_contra hne
  have hc : f n = 0 ∧ w n = 1 ∨ f n = 1 ∧ w n = 0 := by
    have := hf n
    have := hw n
    omega
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁] at hFn
    rw [h₂] at hWn
    push_cast at hFn hWn
    rw [abs_of_nonneg (show 0 ≤ binaryTail w n - 1 / 2 by linarith [hW.1])] at h
    linarith [hF.2, neg_abs_le (binaryTail f n - binaryTail w n)]
  · rw [h₁] at hFn
    rw [h₂] at hWn
    push_cast at hFn hWn
    rw [abs_of_nonpos (show binaryTail w n - 1 / 2 ≤ 0 by linarith [hW.2])] at h
    linarith [hF.1, le_abs_self (binaryTail f n - binaryTail w n)]

private theorem binary_prefix_of_scaled_close {f w : ℕ → ℕ} {H : ℕ}
    (hf : ∀ j, f j ≤ 1) (hw : ∀ j, w j ≤ 1) (hp : Periodic w H) (hH : 0 < H)
    (L n : ℕ) (h : |binaryTail f n - binaryTail w n| * 2 ^ L * (2 ^ H - 1) < 1) :
    ∀ j < L, f (n + j) = w (n + j) := by
  let M : ℝ := 2 ^ H - 1
  have hM : 0 < M := sub_pos.mpr (one_lt_pow₀ (by norm_num) hH.ne')
  induction L generalizing n with
  | zero => omega
  | succ L ih =>
    have hpow : (2 : ℝ) ≤ 2 ^ (L + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ L + 1 by omega)
    have hscaled : |binaryTail f n - binaryTail w n| * 2 * M < 1 := by
      refine lt_of_le_of_lt ?_ h
      gcongr
    have hgrid := grid_distance_half hH (periodic_binary_grid hw hp n)
    have hclose : |binaryTail f n - binaryTail w n| < |binaryTail w n - 1 / 2| := by
      have hh := hscaled.trans_le hgrid
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hh hM.le) (by norm_num)
    have hhead := binary_head_of_close hf hw n hclose
    have hdiff : binaryTail f (n + 1) - binaryTail w (n + 1) =
        2 * (binaryTail f n - binaryTail w n) := by
      rw [binaryTail_succ hf, binaryTail_succ hw, hhead]
      ring
    have hnext : |binaryTail f (n + 1) - binaryTail w (n + 1)| * 2 ^ L * M < 1 := by
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [pow_succ] at h
      linear_combination h
    intro j hj
    cases j with
    | zero => simpa using hhead
    | succ j =>
      simpa only [show n + 1 + j = n + (j + 1) by omega] using ih (n + 1) hnext j (by omega)

private theorem sparse_prefix_error {f w : ℕ → ℕ} {b : ℕ} (hb : 2 ≤ b)
    (hf : ∀ j, f j ≤ 1) (hw : ∀ j, w j ≤ 1) (L n : ℕ)
    (h : ∀ j < L, f (n + j) = w (n + j)) :
    |expansionTail b f n - expansionTail b w n| * (b : ℝ) ^ L ≤ 1 := by
  have hf' (j : ℕ) : f j < b := (hf j).trans_lt (by omega)
  have hw' (j : ℕ) : w j < b := (hw j).trans_lt (by omega)
  induction L generalizing n with
  | zero =>
    have hF := expansionTail_mem_Icc hb hf' n
    have hW := expansionTail_mem_Icc hb hw' n
    simpa [abs_le] using And.intro (show -1 ≤ expansionTail b f n - expansionTail b w n by
      linarith [hF.1, hW.2]) (show expansionTail b f n - expansionTail b w n ≤ 1 by
      linarith [hF.2, hW.1])
  | succ L ih =>
    have hhead : f n = w n := by simpa using h 0 (by omega)
    have hdiff : expansionTail b f (n + 1) - expansionTail b w (n + 1) =
        (b : ℝ) * (expansionTail b f n - expansionTail b w n) := by
      rw [expansionTail_succ hb hf', expansionTail_succ hb hw', hhead]
      ring
    have hn := ih (n + 1) (fun j hj ↦ by
      rw [show n + 1 + j = n + (j + 1) by omega]
      exact h (j + 1) (by omega))
    rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg b)] at hn
    rw [pow_succ]
    linear_combination hn

private theorem sparse_lt_of_binary_lt {f w : ℕ → ℕ} {b : ℕ} (hb : 3 ≤ b)
    (hf : ∀ j, f j ≤ 1) (hw : ∀ j, w j ≤ 1)
    (hi : (∀ j, binaryTail f j ∈ Set.Ioo 0 1) ∨ (∀ j, binaryTail w j ∈ Set.Ioo 0 1))
    (h : binaryTail f 0 < binaryTail w 0) :
    expansionTail b f 0 < expansionTail b w 0 := by
  rcases lt_trichotomy (expansionTail b f 0) (expansionTail b w 0) with hh | hh | hh
  · exact hh
  · exfalso
    have he : 0 < |binaryTail f 0 - binaryTail w 0| := abs_pos.mpr (sub_ne_zero.mpr h.ne)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (|binaryTail f 0 - binaryTail w 0|)⁻¹
      (by norm_num : (1 : ℝ) < 2)
    have hsmall : |expansionTail b f 0 - expansionTail b w 0| < (2 * (b : ℝ) ^ L)⁻¹ := by
      rw [hh, sub_self, abs_zero]
      positivity
    have hclose := binaryTail_close_of_sparseTail_close hb hf hw L 0 hsmall
    exact (not_le_of_gt ((inv_lt_comm₀ (by positivity) he).mpr hL)) hclose
  · exact False.elim (h.asymm (binaryTail_lt_of_sparseTail_lt hb hw hf hi.symm hh))

private theorem add_error_mem_Ioo {H : ℕ} {x e : ℝ} {side : Bool} (hH : 0 < H)
    (hx : x ∈ Set.Icc 0 1) (hg : ∃ a : ℤ, (2 ^ H - 1) * x = a)
    (h₀ : x = 0 → side = true) (h₁ : x = 1 → side = false)
    (hs : OnSide side e 0) (he : |e| * (2 ^ H - 1) < 1) : x + e ∈ Set.Ioo 0 1 := by
  let M : ℝ := 2 ^ H - 1
  have hM : 0 < M := sub_pos.mpr (one_lt_pow₀ (by norm_num) hH.ne')
  obtain ⟨a, ha⟩ := hg
  have hlow : - (M * e) < 1 := by nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le e) hM.le]
  have hhigh : M * e < 1 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self e) hM.le]
  constructor
  · by_cases hzero : x = 0
    · simpa [hzero, OnSide, h₀ hzero] using hs
    · have ha' : 0 < a := by
        exact_mod_cast (show (0 : ℝ) < a by
          rw [← ha]
          exact mul_pos hM (lt_of_le_of_ne hx.1 (Ne.symm hzero)))
      have ha'' : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
      apply (mul_pos_iff_of_pos_left hM).mp
      nlinarith
  · by_cases hone : x = 1
    · have hep : e < 0 := by simpa [OnSide, h₁ hone] using hs
      linarith
    · let Z : ℤ := (2 : ℤ) ^ H - 1
      have hZ : (Z : ℝ) = M := by dsimp [Z, M]; push_cast; rfl
      have ha' : a < Z := by
        exact_mod_cast (show (a : ℝ) < Z by
          rw [← ha, hZ]
          exact mul_lt_of_lt_one_right hM (lt_of_le_of_ne hx.2 hone))
      have ha'' : (a : ℝ) + 1 ≤ Z := by exact_mod_cast (show a + 1 ≤ Z by omega)
      apply lt_of_mul_lt_mul_left _ hM.le
      nlinarith

private theorem eq_of_congr_unit {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) (h : IntCongr x y) : x = y := by
  obtain ⟨z, hz⟩ := h
  have hl : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hx.1, hy.2])
  have hu : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith [hx.2, hy.1])
  have he : z = 0 := by omega
  simpa [he, sub_eq_zero] using hz

private theorem cycle_prefix_step {d : ℕ → ℕ} {k H p : ℕ} {s : ℤ} {r : ℚ} {c : ℝ}
    (W : SignedPrefixCycle k H p s c) (hd : ∀ j, d j ≤ 1)
    (hi : ∀ j, binaryTail d j ∈ Set.Ioo 0 1) (hk : 2 ≤ k) (hH : 0 < H) (hs : s ≠ 0)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    {C n t L K : ℕ} (hC : |(s : ℝ)| * (2 ^ H - 1) < 2 ^ C)
    (hn : H ≤ n) (hdiv : H ∣ n) (hK : K + C ≤ k * L)
    (hside : OnSide (W.side t) (binaryTail d n) (binaryTail (W.word t) 0))
    (hpref : ∀ j < L, d (n + j) = W.word t j) :
    OnSide (W.side (t + 1)) (binaryTail d (k * n)) (binaryTail (W.word (t + 1)) 0) ∧
      ∀ j < K, d (k * n + j) = W.word (t + 1) j := by
  let b : ℕ := 2 ^ k
  have hb : 3 ≤ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    dsimp [b]
    omega
  let f (j : ℕ) := d (n + j)
  have hf (j : ℕ) : f j ≤ 1 := hd _
  have hfx (j : ℕ) : binaryTail f j = binaryTail d (n + j) := binaryTail_add_left d n j
  have hfy : expansionTail b f 0 = expansionTail b d n := by simp [expansionTail, f]
  have hfi (j : ℕ) : binaryTail f j ∈ Set.Ioo 0 1 := by rw [hfx]; exact hi _
  let dY := expansionTail b f 0 - expansionTail b (W.word t) 0
  let e := (s : ℝ) * dY
  have hys : OnSide (W.side t) dY 0 := by
    have hx : OnSide (W.side t) (binaryTail f 0) (binaryTail (W.word t) 0) := by
      simpa [hfx] using hside
    cases ht : W.side t
    · simp only [OnSide, ht, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact sub_neg.mpr (sparse_lt_of_binary_lt hb hf (W.digits t) (Or.inl hfi) hx)
    · simp only [OnSide, ht, ↓reduceIte] at hx ⊢
      exact sub_pos.mpr (sparse_lt_of_binary_lt hb (W.digits t) hf (Or.inr hfi) hx)
  have hne : dY ≠ 0 := by cases ht : W.side t <;> simp [ht, OnSide] at hys <;> linarith
  have hes : OnSide (W.side (t + 1)) e 0 := by
    rw [W.step_side]
    by_cases hsign : 0 < s
    · have hs' : (0 : ℝ) < s := by exact_mod_cast hsign
      cases ht : W.side t <;> simp [OnSide, ht, hsign] at hys ⊢
      · exact mul_neg_of_pos_of_neg hs' hys
      · exact mul_pos hs' hys
    · have hs' : (s : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (not_lt.mp hsign) hs)
      cases ht : W.side t <;> simp [OnSide, ht, hsign] at hys ⊢
      · exact mul_pos_of_neg_of_neg hs' hys
      · exact mul_neg_of_neg_of_pos hs' hys
  have hybound : |dY| * (b : ℝ) ^ L ≤ 1 :=
    sparse_prefix_error (by omega) hf (W.digits t) L 0 (by simpa [f] using hpref)
  let M : ℝ := 2 ^ H - 1
  have hM : 0 < M := sub_pos.mpr (one_lt_pow₀ (by norm_num) hH.ne')
  have hpow : (2 : ℝ) ^ K * 2 ^ C ≤ (b : ℝ) ^ L := by
    dsimp [b]
    push_cast
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hK
  have hcalc : |e| * 2 ^ K * M < 1 := by
    change |(s : ℝ) * dY| * 2 ^ K * M < 1
    rw [abs_mul]
    calc
      |(s : ℝ)| * |dY| * 2 ^ K * M = (|dY| * 2 ^ K) * (|(s : ℝ)| * M) := by ring
      _ < (|dY| * 2 ^ K) * 2 ^ C :=
        mul_lt_mul_of_pos_left hC (mul_pos (abs_pos.mpr hne) (by positivity))
      _ = |dY| * (2 ^ K * 2 ^ C) := by ring
      _ ≤ |dY| * (b : ℝ) ^ L := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ 1 := hybound
  have hshort : |e| * M < 1 := by
    refine lt_of_le_of_lt ?_ hcalc
    have hpow' : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (abs_nonneg e)) hM.le
    simpa using hle
  let x := binaryTail (W.word (t + 1)) 0
  have hxi : x + e ∈ Set.Ioo 0 1 := add_error_mem_Ioo hH
    (binaryTail_mem_Icc (W.digits (t + 1)) 0)
    (periodic_binary_grid (W.digits (t + 1)) (W.periodic (t + 1)) 0)
    (W.side_zero (t + 1)) (W.side_one (t + 1)) hes hshort
  obtain ⟨u, hu⟩ := signed_tail_eq hd (by omega : 2 ≤ 2 ^ k) hr n
  obtain ⟨v, hv⟩ := hc (k * n) (dvd_mul_of_dvd_right hdiv k)
    (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨a, ha⟩ := W.step t
  have hcongr : IntCongr (binaryTail d (k * n)) (x + e) := by
    refine ⟨u + v - a, ?_⟩
    dsimp [x, e, dY]
    rw [hfy]
    push_cast
    linear_combination hu + hv - ha
  have hxe := eq_of_congr_unit (binaryTail_mem_Icc hd _) hxi hcongr
  constructor
  · rw [hxe]
    cases ht : W.side (t + 1) <;> simp [ht, OnSide] at hes ⊢ <;> linarith
  let g (j : ℕ) := d (k * n + j)
  have hgx : binaryTail g 0 = binaryTail d (k * n) := by
    simpa [g] using binaryTail_add_left d (k * n) 0
  have herr : |binaryTail g 0 - x| * 2 ^ K * M < 1 := by
    simpa [hgx, hxe] using hcalc
  simpa [g] using binary_prefix_of_scaled_close (fun j ↦ hd (k * n + j))
    (W.digits (t + 1)) (W.periodic (t + 1)) hH K 0 herr

/-- Long zero runs and positive limiting digit mean put every binary tail strictly
between zero and one. -/
theorem interior_of_zero_runs_and_mean {d : ℕ → ℕ} {δ : ℝ}
    (hd : ∀ j, d j ≤ 1) (hδ : 0 < δ)
    (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ))
    (n : ℕ) : binaryTail d n ∈ Set.Ioo 0 1 := by
  constructor
  · apply binaryTail_pos hd _ n
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (eventually_exists_ne_zero_of_tendsto_mean hδ hmean (b := 2) (by decide) (j := 1) one_pos)
    intro N
    obtain ⟨j, -, hj⟩ := hT (T + N) (by omega)
    refine ⟨1 * 2 ^ (T + N) + j, ?_, hj⟩
    have := @Nat.lt_two_pow_self (T + N)
    omega
  · apply binaryTail_lt_one hd _ n
    intro N
    obtain ⟨i, hi, -, h⟩ := exists_aligned_run h₀ (H := 1) one_pos N 1
    exact ⟨i, hi, by have he := h 0 one_pos; simp at he; omega⟩

/-- Starting with one long aligned zero block, a signed cycle would force zero blocks
at a fixed proportional scale along an unbounded sequence of indices. -/
theorem cycleGrowthObstruction_proof : cycleGrowthObstruction := by
  intro d k H p s r c δ hd hk hH hp hs hδ hrun hmean hc hr W
  have hi := interior_of_zero_runs_and_mean hd hδ hrun hmean
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (|(s : ℝ)| * (2 ^ H - 1))
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn, hmod, hrun'⟩ := exists_aligned_run hrun hH H (C + 1)
  have hn₀ : 0 < n := hH.trans_le hn
  have hzero : W.word 0 = fun _ ↦ 0 := by simpa using W.zeros 0
  have hXzero : binaryTail (W.word 0) 0 = 0 := by simp [hzero, binaryTail]
  have hstep (t : ℕ) : OnSide (W.side t) (binaryTail d (n * k ^ t)) (binaryTail (W.word t) 0) ∧
      ∀ j < C + k ^ t, d (n * k ^ t + j) = W.word t j := by
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa [OnSide, W.side_zero 0 hXzero, hXzero] using (hi n).1
      · simpa [hzero] using hrun'
    | succ t ih =>
      have hindex : k * (n * k ^ t) = n * k ^ (t + 1) := by rw [pow_succ]; ring
      have hlength : C + k ^ (t + 1) + C ≤ k * (C + k ^ t) := by
        have haux : 2 * C ≤ k * C := Nat.mul_le_mul_right C hk
        rw [pow_succ, Nat.mul_add, Nat.mul_comm k (k ^ t)]
        omega
      have hnt : H ≤ n * k ^ t := hn.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
      have hdiv : H ∣ n * k ^ t := dvd_mul_of_dvd_left hmod _
      simpa only [hindex] using cycle_prefix_step W hd hi hk hH hs hr hc hC hnt hdiv
        hlength ih.1 ih.2
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_exists_ne_zero_of_tendsto_mean hδ hmean hk hn₀)
  have hlarge : T ≤ p * T := Nat.le_mul_of_pos_left T hp
  obtain ⟨j, hj, hjne⟩ := hT (p * T) hlarge
  have hsame := (hstep (p * T)).2 j (by omega)
  rw [W.zeros T] at hsame
  exact hjne hsame

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.cycleGrowthObstruction_proof
