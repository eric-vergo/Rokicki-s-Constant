/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthMachine
import research.CrossBaseEighthTargets

/-! # Division of a real reading into integer and fractional parts -/

namespace RokickiConstant.CrossBase.Eighth

/-- A sequence of open-unit representatives under doubling. -/
structure Orbit (U : ℕ → ℝ) : Prop where
  unit : ∀ i, U i ∈ Set.Ioo 0 1
  shift : ∀ i, IntCongr (2 * U i) (U (i + 1))

noncomputable def rem (u : ℝ) : ℕ := ⌊3 * u⌋.toNat

noncomputable def part (u : ℝ) : ℝ := 3 * u - rem u

noncomputable def lead (u : ℝ) : Bool := decide (1 ≤ 2 * u)

variable {U V : ℕ → ℝ} {u v : ℝ}

theorem decompose (hu : u ∈ Set.Ioo 0 1) :
    rem u < 3 ∧ part u ∈ Set.Ico 0 1 := by
  have hn : 0 ≤ ⌊3 * u⌋ := Int.floor_nonneg.mpr (by linarith [hu.1])
  have ht : ⌊3 * u⌋ < 3 := Int.floor_lt.mpr (by push_cast; linarith [hu.2])
  unfold part rem
  refine ⟨by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

theorem part_unique (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1)
    (hc : IntCongr (3 * u) v) : part u = v := by
  obtain ⟨z, hz⟩ := hc
  have he : ⌊3 * u⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hn : 0 ≤ z := he ▸ Int.floor_nonneg.mpr (by linarith [hu.1])
  unfold part rem
  rw [he, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  linarith

theorem lead_shift (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1)
    (hc : IntCongr (2 * u) v) : 2 * u - v = (lead u).toNat := by
  obtain ⟨z, hz⟩ := hc
  have hn : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [hu.1, hv.2])
  have hp : z < 2 := by exact_mod_cast (show (z : ℝ) < 2 by linarith [hu.2, hv.1])
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · norm_num at hz
    simp [lead, show ¬ 1 ≤ 2 * u by linarith [hv.2], hz]
  · norm_num at hz
    simp [lead, show 1 ≤ 2 * u by linarith [hv.1], hz]

theorem division (h : Orbit U) (i : ℕ) {a : Bool}
    (ha : part (U (i + 1)) = 2 * part (U i) - a.toNat) :
    rem (U (i + 1)) = step (rem (U i)) a ∧
    lead (U i) = decide (3 ≤ 2 * rem (U i) + a.toNat) := by
  have ht := lead_shift (h.unit i) (h.unit (i + 1)) (h.shift i)
  have he : 2 * rem (U i) + a.toNat = 3 * (lead (U i)).toNat + rem (U (i + 1)) := by
    unfold part at ha
    exact_mod_cast (show (2 : ℝ) * rem (U i) + a.toNat =
      3 * ((lead (U i)).toNat : ℝ) + rem (U (i + 1)) by linarith)
  have hr := (decompose (h.unit (i + 1))).1
  unfold step
  cases hlead : lead (U i) <;> rw [hlead] at he <;> simp at he ⊢ <;> omega

theorem compare_parts (h : Orbit U) (g : Orbit V) (i : ℕ) {a b : Bool}
    (ha : part (U (i + 1)) = 2 * part (U i) - a.toNat)
    (hb : part (V (i + 1)) = 2 * part (V i) - b.toNat) :
    decide (part (U i) < part (V i)) =
      back a b (decide (part (U (i + 1)) < part (V (i + 1)))) := by
  have h₁ := (decompose (h.unit (i + 1))).2
  have h₂ := (decompose (g.unit (i + 1))).2
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> norm_num [back] at ha hb ⊢ <;>
    first | linarith [h₁.1, h₁.2, h₂.1, h₂.2] | constructor <;> intro <;> linarith

theorem compare_rems (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) :
    decide (u < v) = if rem u == rem v then decide (part u < part v)
      else decide (rem u < rem v) := by
  have h₁ := (decompose hu).2
  have h₂ := (decompose hv).2
  unfold part at *
  rcases lt_trichotomy (rem u) (rem v) with h | h | h
  · have h' : (rem u : ℝ) + 1 ≤ rem v := by exact_mod_cast h
    simp [h.ne, h, show u < v by linarith [h₁.2, h₂.1]]
  · simp [h]
  · have h' : (rem v : ℝ) + 1 ≤ rem u := by exact_mod_cast h
    simp [h.ne', h.not_gt, show ¬ u < v by linarith [h₁.1, h₂.2]]

end RokickiConstant.CrossBase.Eighth
