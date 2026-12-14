/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedSubspaceTargets

/-! # Removing fixed prime factors using the number-field product formula -/

open NumberField Finset
namespace RokickiConstant.MixedPower

private noncomputable def partialHeight (V : Finset (FinitePlace ℚ)) : ℕ →* ℝ where
  toFun n := n * ∏ v ∈ V, v (n : ℚ)
  map_one' := by simp
  map_mul' m n := by simp only [Nat.cast_mul, map_mul, prod_mul_distrib]; ring

theorem finite_int_le_one (v : FinitePlace ℚ) (a : ℤ) : v (a : ℚ) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_intCast_le_one
    (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

private theorem partialHeight_le (V : Finset (FinitePlace ℚ)) (n : ℕ) :
    partialHeight V n ≤ n := by
  refine mul_le_of_le_one_right (Nat.cast_nonneg n) (prod_le_one₀
    (fun v _ ↦ apply_nonneg v (n : ℚ)) fun v _ ↦ ?_)
  simpa using finite_int_le_one v n

private theorem support_cover (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ∃ V : Finset (FinitePlace ℚ), ∀ p ∈ S, partialHeight V p = 1 := by
  classical
  have hf (p : S) := FinitePlace.hasFiniteMulSupport
    (show (p.val : ℚ) ≠ 0 by exact_mod_cast (hs _ p.prop).ne_zero)
  let V := S.attach.biUnion fun p ↦ (hf p).toFinset
  refine ⟨V, fun p hp ↦ ?_⟩
  have hc : Function.mulSupport (fun v : FinitePlace ℚ ↦ v (p : ℚ)) ⊆ V := by
    intro v hv
    exact mem_biUnion.mpr ⟨⟨p,hp⟩, mem_attach _ _, (hf ⟨p,hp⟩).mem_toFinset.mpr hv⟩
  have h := prod_abs_eq_one (show (p : ℚ) ≠ 0 by exact_mod_cast (hs _ hp).ne_zero)
  rw [finprod_eq_prod_of_mulSupport_subset _ hc] at h
  change (p : ℝ) * ∏ v ∈ V, v (p : ℚ) = _
  simpa [Rat.infinitePlace_apply] using h

theorem stripPlacesLaw_proof : stripPlacesLaw := by
  intro S hs
  obtain ⟨V,hV⟩ := support_cover S hs
  refine ⟨V, fun a ha ↦ ?_⟩
  have he : partialHeight V a.natAbs =
      |(a : ℝ)| * ∏ v ∈ V, v (a : ℚ) := by
    rcases le_total 0 a with h | h
    · simp [partialHeight, abs_of_nonneg (show (0:ℚ) ≤ a by exact_mod_cast h)]
    · simp [partialHeight, abs_of_nonpos (show (a:ℚ) ≤ 0 by exact_mod_cast h)]
  rw [← he]
  have hd : a.natAbs = (∏ p ∈ a.natAbs.primeFactors ∩ S, p ^ a.natAbs.factorization p) *
      outside S a := by
    rw [outside, prod_inter_mul_prod_sdiff]
    exact Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr ha)
  conv_lhs => rw [hd, map_mul, map_prod]
  have he' : (∏ p ∈ a.natAbs.primeFactors ∩ S,
      partialHeight V (p ^ a.natAbs.factorization p)) = 1 := by
    refine prod_eq_one fun p hp ↦ ?_
    rw [map_pow, hV p (mem_inter.mp hp).2, one_pow]
  rw [he', one_mul]
  exact partialHeight_le V _

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.stripPlacesLaw_proof
