/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoDegree

/-! # Joint natural densities of the two ramified quadratic signs -/

open Polynomial Filter Erdos980 Erdos980.NaturalChebotarev
open RokickiConstant.IntegralSplitting RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.FortyTwoNonresidue

theorem positiveTests_split {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 42) :
    (reduction p positiveTests).Splits ↔ eligible p ∧ p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hn (by decide)
  have htests := tests_split hp hn
  unfold reduction at htests
  unfold positiveTests reduction
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C,
    map_neg, map_one, splits_mul (tests_monic.map _).ne_zero
      (X_pow_sub_C_ne_zero (by decide : 0 < 2) _), htests,
    X_pow_sub_C_splits_iff_isKthPower (by decide : 0 < 2)
      (IsPrimitiveRoot.neg_one p hp2)]
  refine and_congr_right fun h ↦ ?_
  have hm := h.2.1
  change (∃ a : ZMod p, a ^ 2 = -1) ↔ _
  rw [show p % 4 = 1 ↔ p % 4 ≠ 3 by omega, ← ZMod.exists_sq_eq_neg_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm.trans (pow_two _)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (pow_two _).trans ha.symm⟩⟩

private theorem scaled {f : ℤ[X]} (hf : f.Monic) (A : ℕ → Prop)
    (h : ∀ p, p.Prime → ¬ p ∣ 42 → ((reduction p f).Splits ↔ eligible p ∧ A p)) :
    Tendsto (fun X ↦ (count eligible A X : ℝ) / erdos980Scale X) atTop
      (𝓝 ((Module.finrank ℚ (FieldOf f) : ℝ)⁻¹)) := by
  classical
  have H := prime_ratio_of_reduction hf (fun p ↦ eligible p ∧ A p) (fun _ he ↦ he.1.1)
    (Set.Iic 42) (Set.finite_Iic _) (fun p hp he ↦ h p hp
      (fun hd ↦ he (Nat.le_of_dvd (by decide) hd)))
  simpa [primeCount, count, eligible, and_assoc] using H

/-- Relative density from a splitting polynomial with a specified relative degree. -/
theorem density_from_degree {f : ℤ[X]} (hf : f.Monic) (A : ℕ → Prop)
    (h : ∀ p, p.Prime → ¬ p ∣ 42 → ((reduction p f).Splits ↔ eligible p ∧ A p))
    (n : ℕ) (hdeg : Module.finrank ℚ (FieldOf f) = Module.finrank ℚ (FieldOf tests) * n) :
    HasDensity eligible A (1 / n) := by
  have H := scaled tests_monic (fun _ ↦ True) (fun p hp hn ↦ by
    simpa using tests_split hp hn)
  have G := scaled hf A h
  rw [hdeg, Nat.cast_mul] at G
  have hd : (Module.finrank ℚ (FieldOf tests) : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have T := G.div H (inv_ne_zero hd)
  rw [show ((Module.finrank ℚ (FieldOf tests) : ℝ) * n)⁻¹ /
    (Module.finrank ℚ (FieldOf tests) : ℝ)⁻¹ = 1 / n by
      rw [mul_inv_rev, mul_div_cancel_right₀ _ (inv_ne_zero hd), one_div]] at T
  apply T.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  exact div_div_div_cancel_right₀ hX _ _

private theorem mod_four_density : HasDensity eligible (fun p ↦ p % 4 = 1) (1 / 2) := by
  simpa using density_from_degree positiveTests_monic (fun p ↦ p % 4 = 1)
    (fun _ ↦ positiveTests_split) 2 positiveTests_degree

private theorem count_pos {X : ℕ} (hX : 2143 < X) {A : ℕ → Prop} (ha : A 2143) :
    0 < count eligible A X := by
  classical
  exact Finset.card_pos.mpr ⟨2143, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hX, both_patterns_occur.1.1, ha⟩⟩

/-- On the eligible population the two square signs agree, with each sign of density one half. -/
theorem jointSquareLaw_proof : jointSquareLaw := by
  classical
  have he (p : ℕ) (h : eligible p) :
      (IsSquare (3 : ZMod p) ↔ p % 4 = 1) ∧ (IsSquare (7 : ZMod p) ↔ p % 4 = 1) :=
    ⟨isSquare_iff_mod_four (q := 3) h.1 h.2.1 (Or.inl rfl),
      isSquare_iff_mod_four (q := 7) h.1 h.2.1 (Or.inr rfl)⟩
  have ht : HasDensity eligible (fun _ ↦ True) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 2143] with X hX
    have hc : 0 < count eligible (fun _ ↦ True) X := count_pos hX trivial
    exact (div_self (by exact_mod_cast hc.ne' : (count eligible (fun _ ↦ True) X : ℝ) ≠ 0)).symm
  have hm := density_diff eligible (fun _ _ ↦ trivial) ht mod_four_density
  norm_num at hm
  refine ⟨fun _ h ↦ three_iff_seven h.1 h.2.1, ?_, ?_⟩
  · apply mod_four_density.congr'
    filter_upwards with X
    have heq : (fun p ↦ eligible p ∧ p % 4 = 1) =
        (fun p ↦ eligible p ∧ IsSquare (3 : ZMod p) ∧ IsSquare (7 : ZMod p)) := by
      funext p
      exact propext (and_congr_right fun h ↦ by rw [(he p h).1, (he p h).2, and_self])
    simp only [count, heq]
  · apply hm.congr'
    filter_upwards with X
    have heq : (fun p ↦ eligible p ∧ ¬ p % 4 = 1) =
        (fun p ↦ eligible p ∧ ¬ IsSquare (3 : ZMod p) ∧ ¬ IsSquare (7 : ZMod p)) := by
      funext p
      exact propext (and_congr_right fun h ↦ by rw [(he p h).1, (he p h).2, and_self])
    simp only [count, heq]

end RokickiConstant.FortyTwoNonresidue
