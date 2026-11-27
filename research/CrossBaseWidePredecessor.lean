/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOneSidedLift
import research.CrossBaseWideCoding
import research.CrossBaseDeepPredecessor
import research.CrossBaseBilateralCompression

/-! # One-sided predecessors for signed integer slopes of arbitrary size -/

namespace RokickiConstant.CrossBase

/-- A binary tail approaches this side on every refined index progression. -/
def deepOneSided (p : Bool) (d : ℕ → ℕ) (k H : ℕ) (x : ℝ) : Prop :=
  ∀ j : ℕ, OneSided p (phaseTails d (k ^ j * H) (k ^ j * H)) x

/-- Even after an affine sparse image wraps around the circle several times, each
realized side of each binary state has a common sparse predecessor at all depths. -/
theorem exists_oneSided_sparse_predecessor {p : Bool} {d : ℕ → ℕ} {k H : ℕ} {r : ℚ}
    {s : ℤ} {c x : ℝ} (hd : ∀ j, d j ≤ 1) (hk : 2 ≤ k) (hs : s ≠ 0)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : deepOneSided p d k H x) :
    ∃ y : ℝ, IntCongr x (c + s * y) ∧ ∀ j : ℕ,
      OneSided (if 0 < (s : ℝ) then p else !p)
        (expansionTail (2 ^ k) d '' positivePhase (k ^ j * H)) y := by
  let D (j : ℕ) := k ^ j * H
  let S (j : ℕ) := expansionTail (2 ^ k) d '' positivePhase (D j)
  let T (j : ℕ) := (fun y : ℝ ↦ c + s * y) '' S j
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hD {i j : ℕ} (hij : i ≤ j) : D i ∣ D j :=
    mul_dvd_mul_right (pow_dvd_pow _ hij) _
  have hle {i j : ℕ} (hij : i ≤ j) : D i ≤ D j :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hij)
  have hT : Antitone T := by
    intro i j hij
    apply Set.image_mono
    apply Set.image_mono
    rintro n ⟨hn, hdiv⟩
    exact ⟨(hle hij).trans hn, (hD hij).trans hdiv⟩
  have hbound : T 0 ⊆ Set.Icc (c - |(s : ℝ)|) (c + |(s : ℝ)|) := by
    rintro _ ⟨_, ⟨n, -, rfl⟩, rfl⟩
    have hY := expansionTail_mem_Icc hb (fun j ↦ (hd j).trans_lt hb) n
    have hprod : |(s : ℝ) * expansionTail (2 ^ k) d n| ≤ |(s : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hY.1]
      simpa using mul_le_mul_of_nonneg_left hY.2 (abs_nonneg (s : ℝ))
    obtain ⟨h₁, h₂⟩ := abs_le.mp hprod
    constructor <;> linarith
  have hcircle (j : ℕ) : OneSided p {z | ∃ n : ℤ, z - n ∈ T j} x := by
    have hh (i : ℕ) (hi : D j ∣ i) (hn : D j ≤ i) := hc i
      (dvd_trans (dvd_mul_left H (k ^ j)) hi)
      ((Nat.le_mul_of_pos_left H (pow_pos (by omega) j)).trans hn)
    apply (OneSided.mono (hx (j + 1)) ?_).mono (affine_witnesses hd hb hr hh)
    have he : k ^ (j + 1) * H = k * D j := by dsimp [D]; rw [pow_succ]; ring
    rw [he]
    rintro z ⟨i, hi, him, rest⟩
    exact ⟨i, (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hi, him, rest⟩
  obtain ⟨n, hn⟩ := commonOneSidedLift_proof p T _ _ x hT hbound hcircle
  let y := (x - n - c) / s
  have hy : c + s * y = x - n := by dsimp [y]; field_simp [hsr]; ring
  refine ⟨y, ⟨n, by rw [hy]; ring⟩, fun j ↦ ?_⟩
  apply OneSided.affine_inverse hsr (c := c)
  rw [hy]
  exact hn j

/-- Strict one-sided limits of sparse readings compress to the same side in binary,
including words which are constantly zero or constantly one. -/
theorem OneSided.binaryTail_image {p : Bool} {b : ℕ} (hb : 3 ≤ b)
    {d w : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (hw : ∀ j, w j ≤ 1)
    (hint : ∀ j, binaryTail d j ∈ Set.Ioo 0 1) {I : Set ℕ}
    (h : OneSided p (expansionTail b d '' I) (expansionTail b w 0)) :
    OneSided p (binaryTail d '' I) (binaryTail w 0) := by
  intro e he
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt e⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hsmall : ((2 : ℝ) ^ L)⁻¹ < e := by rwa [inv_lt_comm₀ (by positivity) he]
  obtain ⟨_, ⟨n, hn, rfl⟩, hdist, hside⟩ := h ((2 * (b : ℝ) ^ L)⁻¹) (by positivity)
  let f (j : ℕ) := d (n + j)
  have hf (j : ℕ) : f j ≤ 1 := hd _
  have hx (j : ℕ) : binaryTail f j = binaryTail d (n + j) := by simp [binaryTail, f, Nat.add_assoc]
  have hy : expansionTail b f 0 = expansionTail b d n := by simp [expansionTail, f]
  have hI (j : ℕ) : binaryTail f j ∈ Set.Ioo 0 1 := hx j ▸ hint _
  rw [← hy] at hdist hside
  have hx' : binaryTail f 0 = binaryTail d n := by simpa using hx 0
  refine ⟨_, ⟨n, hn, rfl⟩, ?_, ?_⟩
  · rw [← hx']
    exact (binaryTail_close_of_sparseTail_close hb hf hw L 0 hdist).trans_lt hsmall
  · rw [← hx']
    cases p
    · exact binaryTail_lt_of_sparseTail_lt hb hf hw (.inl hI) hside
    · exact binaryTail_lt_of_sparseTail_lt hb hw hf (.inr hI) hside

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.exists_oneSided_sparse_predecessor
