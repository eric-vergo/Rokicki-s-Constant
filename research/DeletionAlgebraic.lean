/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionAffine
import research.DeletionConvergence
import research.DeletionSingleStep

/-! # A polynomial dependence of the readings would imply transcendence -/

open Filter Topology Real
namespace RokickiConstant.SparseDeletion

theorem follows_unused : unusedLabels follows := by
  intro S hS
  rw [frequently_atTop]
  intro N
  obtain ⟨j, hj⟩ := (hS.image (fun x ↦ prefixLabel x N)).exists_notMem
  refine ⟨N.pair j, Nat.left_le_pair _ _, fun x hx he ↦ hj ⟨x, hx, ?_⟩⟩
  exact (show j = prefixLabel x N by simpa [follows] using he).symm

theorem trunc_abs {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (m : ℕ) : |trunc f m| ≤ 1 := by
  have h := binaryTail_mem_Icc hf 0
  have ht := binaryTail_mem_Icc hf (m+1)
  have hu := div_le_self ht.1 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m+1))
  have hl := div_nonneg ht.1 (by positivity : (0 : ℝ) ≤ 2 ^ (m+1))
  rw [trunc, abs_le]
  constructor <;> linarith [h.1, h.2, ht.2]

/-- Vanishing on finite approximants supplies the missing baseline coordinate. -/
theorem selector_transfer {ι : Type} (a : ι → ℕ → Prop) (hu : unusedLabels a)
    (ha : AlgebraicIndependent ℚ (fun i ↦ primeReading (selector (a i)) - primeReading baseline))
    (hv : let x := fun o : Option ι ↦ o.elim (primeReading baseline)
              (fun i ↦ binaryTail (switched (a i)) 0)
          let y := fun n (o : Option ι) ↦ o.elim (finiteValue n)
              (fun i ↦ trunc (switched (a i)) (pairSlot n))
          (∀ o (D : ℕ), Tendsto (fun n ↦ (2 : ℝ) ^ (D * (pairSlot n + 1)) * (y n o - x o))
            atTop (𝓝 0)) →
          ∀ P : MvPolynomial (Option ι) ℚ, MvPolynomial.aeval x P = 0 →
            ∀ᶠ n in atTop, MvPolynomial.aeval (y n) P = 0) :
    AlgebraicIndependent ℚ (fun o : Option ι ↦
      o.elim (primeReading baseline) (fun i ↦ primeReading (selector (a i)))) := by
  let e := fun n ↦ pairSlot n + 1
  let f := fun i ↦ switched (a i)
  let x := fun o : Option ι ↦ o.elim (primeReading baseline) (fun i ↦ binaryTail (f i) 0)
  let y := fun n (o : Option ι) ↦ o.elim (finiteValue n) (fun i ↦ trunc (f i) (pairSlot n))
  have hf (i j) : f i j ≤ 1 := switched_bit _ _
  have hs (i j) (hj : j ∉ Set.range pairSlot) : f i j = 0 := by simp [f, switched, hj]
  have ht (o) (D : ℕ) :
      Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (y n o - x o)) atTop (𝓝 0) := by
    cases o with
    | none => exact finite_fast D
    | some i => exact trunc_fast pairSlot_rapid (hf i) (hs i) D
  have hm (S : Set ι) (hS : S.Finite) : ∃ᶠ n in atTop,
      y (n+1) none ≠ y n none ∧ ∀ i ∈ S, y (n+1) (some i) = y n (some i) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hk, hp⟩ := frequently_atTop.mp (hu S hS) (N+1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨n, by omega, finite_ne n, fun i hi ↦ sub_eq_zero.mp ?_⟩
    change trunc (f i) (pairSlot (n+1)) - trunc (f i) (pairSlot n) = 0
    rw [trunc_step pairSlot_rapid (hf i) (hs i)]
    classical
    simp [f, switched_pair, hp i hi]
  simp_rw [selector_difference] at ha
  have hx : AlgebraicIndependent ℚ x :=
    independent_extra (y := y) ha (fun i ↦ by simpa using (ht i 0).add_const (x i))
      hm (hv ht)
  apply translate_option
  simp_rw [selector_difference]
  exact hx

theorem fullSelectorLaw_proof : fullSelectorLaw := by
  intro ι a hu ha hr
  let K := IntermediateField.adjoin ℚ ({rokickiConstant} : Set ℝ)
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ by obtain rfl : x = rokickiConstant := hx; exact hr.isIntegral)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℝ := K.subtype
  let z : K := ⟨rokickiConstant, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let e := fun n ↦ pairSlot n + 1
  let f := fun i ↦ switched (a i)
  let y := fun n (o : Option ι) ↦ o.elim (finiteValue n) (fun i ↦ trunc (f i) (pairSlot n))
  have hf (i j) : f i j ≤ 1 := switched_bit _ _
  have hc (o) : controlled σ e (fun n ↦ y n o) := by
    cases o with
    | none =>
      exact controlled.affine σ z (fun n ↦ Nat.succ_le_succ (pairSlot_rapid.1.id_le n))
        rokickiConstant_mem_Icc (fun n ↦ binaryTail_mem_Icc (finite_bit n) 0) finite_grid
    | some i =>
      exact controlled.dyadic σ (fun n ↦ trunc_grid (hf i) (pairSlot n))
        (fun n ↦ (trunc_abs (hf i) _).trans (one_le_pow₀ (by norm_num)))
  exact selector_transfer a hu ha (fun ht ↦ controlled_transfer hc ht)

theorem dependenceCriterion_proof : dependenceCriterion := by
  intro h hr
  exact h (fullSelectorLaw_proof follows follows_unused pathLaw_proof.2.2.1 hr)

end RokickiConstant.SparseDeletion
