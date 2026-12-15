/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLayerBound
import research.external.CrossBaseCoprimeGrid
import research.external.CrossBaseEighthPeriod
import research.external.CrossBaseQuartet
import research.external.CrossBaseColumn

/-! # Three distinct period layers for the actual prime series -/

namespace RokickiConstant.External

open CrossBase

/-- Every signed offset outside the fifteenths grid needs three
different prime layers in its odd denominator. -/
theorem three_mul_add_sub_digitSeries_fourth_layers : layerRestriction := by
  intro Q t A ho h
  by_cases hq : (Q : ℤ) ∣ 15 * A
  · exact .inl hq
  right
  apply Layers.three ho
  · intro L hL hd
    exact hq (three_mul_add_sub_digitSeries_fourth_odd_eighth_period hL ho.pos hd t A h)
  · intro L i j hL hij hd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [mul_comm] at hd
    cases i with
    | zero =>
      exact hq (three_mul_add_sub_digitSeries_fourth_column (a := j) hL ho.pos hd t A h)
    | succ i =>
      have he : 2 * (2 ^ i * L) ∣ 2 ^ j * L := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_dvd_mul (pow_dvd_pow 2 (by omega : i + 1 ≤ j)) (dvd_refl L)
      have hl := hL.pos
      have hn := three_mul_add_sub_digitSeries_fourth_ne_quartet
        (by positivity) (by positivity) he ho.pos hd t A
      exact h.elim hn.1 hn.2

/-- In reduced form the only possible small odd denominator is fifteen.
The arithmetic lower bound does not assert attainability by either sign. -/
theorem three_mul_add_sub_digitSeries_fourth_reduced_layers : reducedLayerRestriction := by
  intro Q t A ho hc h
  rcases three_mul_add_sub_digitSeries_fourth_layers Q t A ho h with hd | ht
  · left
    have hd' : Q ∣ 15 * A.natAbs := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd
    have hq : Q ∣ 15 := hc.dvd_of_dvd_mul_right hd'
    have hQ : Q = 1 ∨ Q = 3 ∨ Q = 5 ∨ Q = 15 := by
      have := Nat.le_of_dvd (by decide : 0 < 15) hq
      interval_cases Q <;> first | decide | (exfalso; revert hq; decide)
    rcases hQ with h₁ | h₃ | h₅ | h₁₅
    · have he := three_mul_add_sub_digitSeries_fourth_ne (L := 1)
        (by decide) ho.pos (by rw [h₁]; decide) t A
      exact (h.elim he.1 he.2).elim
    · have he := three_mul_add_sub_digitSeries_fourth_ne (L := 1)
        (by decide) ho.pos (by rw [h₃]; decide) t A
      exact (h.elim he.1 he.2).elim
    · subst Q
      push_cast at h
      have he := three_mul_add_sub_digitSeries_fourth_ne_fifths t A
      exact (h.elim he.1 he.2).elim
    · exact h₁₅
  · exact .inr ⟨ht, Layers.lower_bound ho ht⟩

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_layers
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_reduced_layers
