/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterCoordinateTargets
import research.CharacterCyclotomicImage

/-! # Independence of rational coordinates of Dirichlet character readings -/

open Finset
namespace RokickiConstant.ShiuHypothesis

variable {K ι : Type*} [Field K] [CharZero K] [Finite ι] {q h b : ℕ} [NeZero q]

/-- For a character of order greater than one, the coordinate prime readings in every rational
basis of its cyclotomic field are linearly independent together with one. -/
theorem characterCoordinateRank (H : ShiuHypothesis q) (hb : 2 ≤ b) (hh : 1 < h)
    [IsCyclotomicExtension {h} ℚ K] (χ : DirichletCharacter K q) (hχ : orderOf χ = h)
    (e : Module.Basis ι ℚ K) : CharacterCoordinateRank e χ b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [CharacterCoordinateRank, Fintype.linearIndependent_iff]
  intro f hf
  let L : K →ₗ[ℚ] ℚ := ∑ i, f (some i) • e.coord i
  let w (u : (ZMod q)ˣ) := L (χ u)
  have hsum : ∑ u, (w u : ℝ) * Real.unitClassConstant q b u =
      ∑ i, f (some i) • characterCoordinatesWithOne e χ b (some i) := by
    simp only [characterCoordinatesWithOne, Option.elim, Real.weightedResidueConstant_eq_sum hb,
      Rat.smul_def, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro u _
    simp [w, L, sum_mul, mul_assoc, Module.Basis.coord_apply]
  rw [Fintype.sum_option] at hf
  obtain ⟨t, ht, h0⟩ := (H.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff hb (f none) w).1
    (by rw [hsum]; simpa [characterCoordinatesWithOne, Rat.smul_def] using hf)
  have hzero : ∑ u, w u = 0 := by
    simp only [w, ← map_sum, character_sum_units_eq_zero χ hh hχ, map_zero]
  simp only [ht, sum_const, card_univ, nsmul_eq_mul] at hzero
  have ht0 : t = 0 := (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  have hker : Submodule.span ℚ (Set.range fun u : (ZMod q)ˣ ↦ χ u) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact (ht u).trans ht0)
  rw [character_span_units_eq_top χ (by omega : 0 < h) hχ] at hker
  rintro (_ | i)
  · simp [h0, ht0]
  · have hi : L (e i) = 0 := hker (Submodule.mem_top)
    simpa [L, Module.Basis.coord_apply, Finsupp.single_apply, mul_ite] using hi

end RokickiConstant.ShiuHypothesis

namespace RokickiConstant

variable {K ι : Type*} [Field K] [CharZero K] {q h : ℕ} [NeZero q]

/-- There are exactly one plus Euler's totient many indexed real numbers. -/
theorem card_characterCoordinatesWithOne [Fintype ι] (e : Module.Basis ι ℚ K)
    (hh : 0 < h) [IsCyclotomicExtension {h} ℚ K] : Fintype.card (Option ι) = h.totient + 1 := by
  let : NeZero h := ⟨hh.ne'⟩
  rw [Fintype.card_option, ← Module.finrank_eq_card_basis e,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hh)]

omit [CharZero K] in
/-- Every root of unity in the character image occurs on the actual coprime-prime sequence. -/
theorem ShiuHypothesis.character_range_coprimePrime_eq_roots (H : ShiuHypothesis q)
    (χ : DirichletCharacter K q) (hh : 0 < h) (hχ : orderOf χ = h) :
    Set.range (fun n ↦ χ (coprimePrimeUnit q n)) = {x : K | x ^ h = 1} := by
  rw [← character_range_units_eq_roots χ hh hχ]
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := H.exists_run u 1
    exact ⟨k, congrArg (fun g : (ZMod q)ˣ ↦ χ g) (by simpa using hk 0 (by decide))⟩

end RokickiConstant
