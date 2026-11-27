/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerKernelTargets

/-!
# Finite linear rank of a finite-alphabet kernel gives block transport
-/

open Filter Finset Topology

namespace RokickiConstant

/-- A finite family of generating kernel sequences determines every block by its values
at the block index. The values of each generator belong to the original finite alphabet. -/
theorem hasBlockTransport_of_radixKernel_fg {α R : Type} [Finite α] [Ring R]
    {b : ℕ} (a : ℕ → α) {c : α → R} (hc : Function.Injective c)
    (h : (Submodule.span R (radixKernel b (c ∘ a))).FG) : HasBlockTransport b a := by
  classical
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have hval (f : s) (j : ℕ) : ∃ x, c x = f.val j := by
    obtain ⟨m, r, _, hf⟩ := hs f.property
    exact ⟨a _, by rw [hf]; rfl⟩
  choose label hlabel using hval
  refine ⟨s → α, inferInstance, fun j f ↦ label f j, ?_⟩
  intro m j j' _ _ he r hr
  apply hc
  let E := LinearMap.ker ((LinearMap.proj j : (ℕ → R) →ₗ[R] R) - LinearMap.proj j')
  have hE : Submodule.span R (s : Set (ℕ → R)) ≤ E := by
    apply Submodule.span_le.mpr
    intro f hf
    change f j - f j' = 0
    exact sub_eq_zero.mpr ((hlabel ⟨f, hf⟩ j).symm.trans
      ((congrArg c (congrFun he ⟨f, hf⟩)).trans (hlabel ⟨f, hf⟩ j')))
  have hmem : (fun n ↦ c (a (n * b ^ m + r))) ∈ Submodule.span R (s : Set (ℕ → R)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨m, r, hr, rfl⟩
  exact sub_eq_zero.mp (hE hmem)

/-- In every base at least two, the arithmetic subsequences of the prime coefficients span
an infinite-dimensional vector space over every field, given Shiu and the prime digit mean. -/
theorem ShiuHypothesis.not_fg_radixKernel_rokickiCoeff (K : Type) [Field K]
    (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n)
      atTop (𝓝 (1 / 2))) {b : ℕ} (hb : 2 ≤ b) :
    ¬ (Submodule.span K (radixKernel b fun n ↦ (rokickiCoeff n : K))).FG := by
  intro hfg
  let a (n : ℕ) : Fin 2 := ⟨rokickiCoeff n, by
    cases n with
    | zero => exact Nat.zero_lt_succ 1
    | succ n => exact Nat.lt_succ_of_le (Real.rokickiDigit_le_one n)⟩
  have htransport := hasBlockTransport_of_radixKernel_fg a
    (c := fun x : Fin 2 ↦ (x.val : K))
    (by intro x y hx; fin_cases x <;> fin_cases y <;> norm_num at *) hfg
  obtain ⟨κ, _, f, hf⟩ := htransport
  apply not_hasBlockTransport h.exists_forall_lt_rokickiCoeff_eq_zero
    (fun _ hj ↦ eventually_exists_ne_zero_of_tendsto_mean one_half_pos
      (tendsto_rokickiCoeff_mean hmean) hb hj)
  exact ⟨κ, inferInstance, f, fun m j j' hj hj' hh r hr ↦
    congrArg Fin.val (hf m j j' hj hj' hh r hr)⟩

end RokickiConstant
