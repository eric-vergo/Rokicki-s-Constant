/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateralPredecessor

/-! # Bilateral limits on arbitrarily divisible indices -/

open Real

namespace RokickiConstant.CrossBase

/-- Realization at every index modulus `k ^ j * H`; the witnessing starts may depend on `j`. -/
def deepBilateral (d : ℕ → ℕ) (k H : ℕ) (x : ℝ) : Prop :=
  ∀ j : ℕ, Bilateral (phaseTails d (k ^ j * H) (k ^ j * H)) x

/-- An invertible affine change of coordinates preserves bilateral approximation. -/
theorem bilateral_affine_inverse {S : Set ℝ} {c s y : ℝ} (hs : s ≠ 0)
    (h : Bilateral ((fun v : ℝ ↦ c + s * v) '' S) (c + s * y)) : Bilateral S y := by
  intro e he
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · obtain ⟨⟨_, ⟨u, hu, rfl⟩, hul, hur⟩, ⟨_, ⟨v, hv, rfl⟩, hvl, hvr⟩⟩ :=
      h (-(s * e)) (neg_pos.mpr (mul_neg_of_neg_of_pos hneg he))
    refine ⟨⟨v, hv, ?_, ?_⟩, ⟨u, hu, ?_, ?_⟩⟩
    all_goals apply lt_of_mul_lt_mul_left (a := -s) _ (by linarith); nlinarith
  · obtain ⟨⟨_, ⟨u, hu, rfl⟩, hul, hur⟩, ⟨_, ⟨v, hv, rfl⟩, hvl, hvr⟩⟩ :=
      h (s * e) (mul_pos hpos he)
    refine ⟨⟨u, hu, ?_, ?_⟩, ⟨v, hv, ?_, ?_⟩⟩
    all_goals apply lt_of_mul_lt_mul_left (a := s) _ hpos.le; nlinarith

/-- For a nested family in a common short interval, every depth admits the same bilateral lift. -/
private theorem exists_common_lift {T : ℕ → Set ℝ} {a b x : ℝ}
    (hT : ∀ j, T j ⊆ T 0) (hbound : T 0 ⊆ Set.Icc a b) (hw : b - a < 1)
    (h : ∀ j, Bilateral {z | ∃ n : ℤ, z - n ∈ T j} x) :
    ∃ n : ℤ, ∀ j, Bilateral (T j) (x - n) := by
  obtain ⟨n, hn, hu⟩ := bilateralLift_proof _ _ _ _ hbound hw (h 0)
  refine ⟨n, fun j ↦ ?_⟩
  obtain ⟨m, ⟨hm, hb⟩, -⟩ := bilateralLift_proof _ _ _ _ ((hT j).trans hbound) hw (h j)
  exact hu m ⟨hm, hb.mono (hT j)⟩ ▸ hb

/-- A depth one higher in the binary indices supplies the indexed sparse tails at the
requested depth, translated by the common rational phase. -/
theorem deep_affine_witnesses {d : ℕ → ℕ} {k H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ i, d i ≤ 1) (hk : 2 ≤ k)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : deepBilateral d k H x) (j : ℕ) :
    Bilateral {z | ∃ n : ℤ, z - n ∈ (fun y : ℝ ↦ c + s * y) ''
      (expansionTail (2 ^ k) d '' positivePhase (k ^ j * H))} x := by
  let D := k ^ j * H
  have hHD : H ∣ D := dvd_mul_left _ _
  have hle : H ≤ D := Nat.le_mul_of_pos_left H (pow_pos (by omega) _)
  have hh (i : ℕ) (hi : D ∣ i) (hn : D ≤ i) := hc i (dvd_trans hHD hi) (hle.trans hn)
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  apply (Bilateral.mono (hx (j + 1)) ?_).mono (affine_witnesses hd hb hr hh)
  have he : k ^ (j + 1) * H = k * D := by dsimp [D]; rw [pow_succ]; ring
  rw [he]
  rintro z ⟨i, hi, him, rest⟩
  exact ⟨i, (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hi, him, rest⟩

/-- An integer slope of magnitude less than the sparse base minus one gives one and the same
sparse predecessor at every depth. No alignment of the individual limit word is required. -/
theorem exists_deep_sparse_predecessor {d : ℕ → ℕ} {k H : ℕ} {r : ℚ} {s : ℤ} {c x : ℝ}
    (hd : ∀ i, d i ≤ 1) (hk : 2 ≤ k) (hs : s ≠ 0) (hsmall : |(s : ℝ)| < (2 : ℝ) ^ k - 1)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : deepBilateral d k H x) :
    ∃ y : ℝ, IntCongr x (c + s * y) ∧
      ∀ j : ℕ, Bilateral (expansionTail (2 ^ k) d '' positivePhase (k ^ j * H)) y := by
  let D (j : ℕ) := k ^ j * H
  let S (j : ℕ) := expansionTail (2 ^ k) d '' positivePhase (D j)
  let T (j : ℕ) := (fun y : ℝ ↦ c + s * y) '' S j
  have hHD (j : ℕ) : H ∣ D j := dvd_mul_left _ _
  have hle (j : ℕ) : H ≤ D j := Nat.le_mul_of_pos_left H (pow_pos (by omega) _)
  have hT (j : ℕ) : T j ⊆ T 0 := by
    apply Set.image_mono
    apply Set.image_mono
    rintro n ⟨hn, hd'⟩
    simpa [D, positivePhase] using And.intro ((hle j).trans hn) (dvd_trans (hHD j) hd')
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have hcircle (j : ℕ) : Bilateral {z | ∃ n : ℤ, z - n ∈ T j} x :=
    deep_affine_witnesses hd hk hr hc hx j
  let t : ℝ := (2 : ℝ) ^ k - 1
  have ht : 0 < t := (abs_nonneg (s : ℝ)).trans_lt hsmall
  have hS {y : ℝ} (hy : y ∈ S 0) : y ∈ Set.Icc 0 (1 / t) := by
    obtain ⟨n, -, rfl⟩ := hy
    simpa [t] using expansionTail_binary_mem_Icc hb hd n
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hcommon : ∃ n : ℤ, ∀ j, Bilateral (T j) (x - n) := by
    rcases lt_or_gt_of_ne hsr with hneg | hpos
    · apply exists_common_lift (a := c + s / t) (b := c) hT _ _ hcircle
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨h₁, h₂⟩ := hS hy
        have hmul := mul_le_mul_of_nonpos_left h₂ hneg.le
        rw [mul_one_div] at hmul
        constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le h₁]
      · have : -(s : ℝ) / t < 1 :=
          (div_lt_one ht).mpr (by simpa only [t, abs_of_neg hneg] using hsmall)
        rw [neg_div] at this
        linarith
    · apply exists_common_lift (a := c) (b := c + s / t) hT _ _ hcircle
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨h₁, h₂⟩ := hS hy
        have hmul := mul_le_mul_of_nonneg_left h₂ hpos.le
        rw [mul_one_div] at hmul
        constructor <;> linarith [mul_nonneg hpos.le h₁]
      · have : (s : ℝ) / t < 1 :=
          (div_lt_one ht).mpr (by simpa only [t, abs_of_pos hpos] using hsmall)
        linarith
  obtain ⟨n, hn⟩ := hcommon
  let y := (x - n - c) / s
  have hy : c + s * y = x - n := by dsimp [y]; field_simp [hsr]; ring
  refine ⟨y, ⟨n, by rw [hy]; ring⟩, ?_⟩
  intro j
  apply bilateral_affine_inverse (c := c) hsr
  rw [hy]
  exact hn j

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.exists_deep_sparse_predecessor
