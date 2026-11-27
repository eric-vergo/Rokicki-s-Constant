/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Decoding

/-! # Exact decimal certification from strict interval bounds -/

/-- An open interval fits in a single floor cell exactly when its lower endpoint is at least
the left edge and its upper endpoint is at most the right edge. -/
theorem Int.forall_floor_eq_of_mem_Ioo_iff {l u : ℝ} (hlu : l < u) (k : ℤ) :
    (∀ x ∈ Set.Ioo l u, ⌊x⌋ = k) ↔ (k : ℝ) ≤ l ∧ u ≤ k + 1 := by
  constructor
  · intro h
    constructor
    · by_contra! hk
      obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hlu hk)
      obtain ⟨hxu, hxk⟩ := lt_min_iff.mp hx'
      have hh := (Int.floor_eq_iff.mp (h x ⟨hx, hxu⟩)).1
      linarith
    · by_contra! hk
      obtain ⟨x, hx, hxu⟩ := exists_between (max_lt hlu hk)
      obtain ⟨hlx, hkx⟩ := max_lt_iff.mp hx
      have hh := (Int.floor_eq_iff.mp (h x ⟨hlx, hxu⟩)).2
      linarith
  · rintro ⟨hl, hu⟩ x hx
    exact Int.floor_eq_iff.mpr ⟨hl.trans hx.1.le, hx.2.trans_le hu⟩

/-- Truncation is determined on a strict interval exactly when its endpoint integers agree,
with an exact upper grid point attributed to the cell immediately to its left. -/
theorem Int.forall_floor_eq_floor_of_mem_Ioo_iff {l u : ℝ} (hlu : l < u) :
    (∀ x ∈ Set.Ioo l u, ⌊x⌋ = ⌊l⌋) ↔ ⌊l⌋ = ⌈u⌉ - 1 := by
  rw [Int.forall_floor_eq_of_mem_Ioo_iff hlu, and_iff_right (Int.floor_le l)]
  have h₁ : ⌊l⌋ < ⌈u⌉ := by
    exact_mod_cast (Int.floor_le l).trans_lt (hlu.trans_le (Int.le_ceil u))
  have h₂ : u ≤ (⌊l⌋ : ℝ) + 1 ↔ ⌈u⌉ ≤ ⌊l⌋ + 1 := by
    rw [Int.ceil_le]
    norm_cast
  rw [h₂]
  omega

/-- The exact round-half-up criterion on an open interval, including half-integer endpoints.
To certify `m` decimal places use `l = 10 ^ m * lo` and `u = 10 ^ m * hi`. -/
theorem forall_round_eq_round_of_mem_Ioo_iff {l u : ℝ} (hlu : l < u) :
    (∀ x ∈ Set.Ioo l u, round x = round l) ↔ ⌊l + 1 / 2⌋ = ⌈u + 1 / 2⌉ - 1 := by
  rw [← Int.forall_floor_eq_floor_of_mem_Ioo_iff (show l + 1 / 2 < u + 1 / 2 by linarith)]
  simp only [round_eq]
  constructor
  · intro h x hx
    have he : x - 1 / 2 ∈ Set.Ioo l u := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using h _ he
  · intro h x hx
    exact h _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
