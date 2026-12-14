/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPatternTargets

/-! # Recurrent patterns supply independent coordinates for every tuple of masks -/

open Filter Topology Real MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι : Type} (a : ι → ℕ → Prop)

def patternMask (v : {v // recurrent a v}) (k : ℕ) : Prop := pattern a k = v.val

theorem recurrent_independent :
    AlgebraicIndependent ℚ (maskDiff ∘ patternMask a) := by
  apply (selector_family (patternMask a) ?_).1
  intro S _ v _
  exact v.property.mono fun k h ↦ ⟨h, fun w _ hw he ↦ hw (Subtype.ext (he.symm.trans h))⟩

variable [Fintype ι]

theorem eventually_recurrent : ∀ᶠ k in atTop, recurrent a (pattern a k) := by
  have h : ∀ᶠ k in atTop, ∀ v ∈ Set.univ, pattern a k = v → recurrent a v := by
    refine (Set.finite_univ.eventually_all).mpr fun v _ ↦ ?_
    by_cases hv : recurrent a v
    · exact Eventually.of_forall fun _ _ ↦ hv
    exact (not_frequently.mp hv).mono fun _ h he ↦ (h he).elim
  exact h.mono fun k hk ↦ hk _ (Set.mem_univ _) rfl

open Classical in
theorem eventual_pattern_step (i : ι) :
    ∀ᶠ k in atTop, maskTrunc (k+1) (a i) - maskTrunc k (a i) =
      ∑ v : {v // recurrent a v}, if v.val i then
        maskTrunc (k+1) (patternMask a v) - maskTrunc k (patternMask a v) else 0 := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_recurrent a)] with k hk
  let v : {v // recurrent a v} := ⟨pattern a (k+1), hk⟩
  have step (b : ℕ → Prop) : maskTrunc (k+1) b - maskTrunc k b =
      (if b (k+1) then 1 else 0 : ℝ) / 2 ^ scaleIndex (k+1) := by
    rw [maskTrunc, maskTrunc, trunc_step pairSlot_rapid (switched_bit b)
      (fun m hm ↦ by simp [switched, hm]), switched_pair]
    simp [scaleIndex]
  rw [Finset.sum_eq_single v, step, step]
  · by_cases h : a i (k+1) <;> simp [v, patternMask, pattern, h]
  · intro w _ hw
    have h : ¬patternMask a w (k+1) := fun he ↦ hw (Subtype.ext he.symm)
    simp [step, h]
  · simp

open Classical in
theorem transient_offset :
    ∃ (r : ι → ℚ) (N : ℕ), (∀ i, ∃ z : ℤ, 2^N * r i = z) ∧
      ∀ i, maskDiff (a i) = (r i : ℝ) + ∑ v : {v // recurrent a v},
        if v.val i then maskDiff (patternMask a v) else 0 := by
  classical
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_all.mpr (eventual_pattern_step a))
  let s := fun (i : ι) (k : ℕ) ↦ ∑ v : {v // recurrent a v},
    if v.val i then maskTrunc k (patternMask a v) else 0
  let x := fun (i : ι) (k : ℕ) ↦ maskTrunc k (a i) - s i k
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice (mask_grid.1 K)
  let b := fun i ↦ z (a i) - ∑ v : {v // recurrent a v}, if v.val i then z (patternMask a v) else 0
  let r := fun i ↦ (b i : ℚ) / 2^scaleIndex K
  refine ⟨r, scaleIndex K, fun i ↦ ⟨b i, by unfold r; field_simp⟩, fun i ↦ ?_⟩
  have hx : x i K = r i := by
    simp only [r, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    simp only [b, Int.cast_sub, Int.cast_sum, x, s]
    rw [eq_div_iff (by positivity), mul_comm, mul_sub, Finset.mul_sum]
    rw [hz]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by split <;> simp [hz]
  have he : ∀ᶠ k in atTop, (r i : ℝ) = x i k := by
    filter_upwards [eventually_ge_atTop K] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact hx.symm
    | succ k hk ih =>
      rw [ih]
      have hs : s i (k+1) - s i k = maskTrunc (k+1) (a i) - maskTrunc k (a i) := by
        unfold s
        rw [hK k hk i, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by split <;> simp
      unfold x
      linarith
  rw [← sub_eq_iff_eq_add]
  refine tendsto_nhds_unique ((mask_grid.limit (a i)).sub ?_) (tendsto_const_nhds.congr' he)
  unfold s
  refine tendsto_finsetSum _ fun v _ ↦ ?_
  split <;> simp [mask_grid.limit]

theorem patternLaw_proof : patternLaw := by
  classical
  intro ι _ a
  obtain ⟨r, N, hr, h⟩ := transient_offset a
  refine ⟨r, N, hr, fun P ↦ ?_⟩
  have he : (aeval (maskDiff ∘ patternMask a)).comp (aeval (patternForm a r)) =
      aeval (maskDiff ∘ a) := by
    ext i
    simp [patternForm, h i, apply_ite]
  rw [← he, AlgHom.comp_apply]
  exact map_eq_zero_iff _ (recurrent_independent a)

end RokickiConstant.SparseDeletion
