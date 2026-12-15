/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftDirection
import Mathlib.Data.Finsupp.Encodable

/-! # Simultaneous polynomial avoidance by separated perturbation scales -/

open Filter Topology MvPolynomial
namespace RokickiConstant.GapModel

variable {T : Type} [TopologicalSpace T] {F : T → ℕ → ℝ} {K : Subfield ℝ}

private lemma open_nonzero (h : Continuous F) (P : MvPolynomial ℕ K) :
    IsOpen {u | aeval (F u) P ≠ 0} := by
  suffices Continuous (fun u ↦ aeval (F u) P) from isOpen_ne_fun this continuous_const
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul ((continuous_apply i).comp h)

private lemma dense_nonzero (h : hasScales F) (P : MvPolynomial ℕ K) (hp : P ≠ 0) :
    Dense {u | aeval (F u) P ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U ho hn
  induction P using (measure (fun q : MvPolynomial ℕ K ↦ q.totalDegree)).wf.induction with
  | h P ih =>
    by_cases hv : P.vars = ∅
    · obtain ⟨u,hu⟩ := hn
      refine ⟨u,hu,?_⟩
      have hc := vars_eq_empty_iff_eq_C.mp hv
      have hne : P.coeff 0 ≠ 0 := fun he ↦ hp (hc.trans (by rw [he,map_zero]))
      change aeval (F u) P ≠ 0
      rw [hc,aeval_C]
      exact (map_ne_zero_iff _ (algebraMap K ℝ).injective).mpr hne
    let i := P.vars.min' (Finset.nonempty_iff_ne_empty.mpr hv)
    have hi : i ∈ P.vars := Finset.min'_mem _ _
    obtain ⟨he,hd⟩ := Scales.smaller hi
    obtain ⟨u,hu,hq⟩ := ih (pderiv i P) hd he
    by_contra hempty
    apply hq
    refine Scales.first_derivative h ho ?_ (fun j hj ↦ Finset.min'_le _ _ hj) u hu
    intro v hv'
    exact not_ne_iff.mp fun hne ↦ hempty ⟨v,hv',hne⟩

theorem scalesLaw_proof : scalesLaw := by
  intro X hX hB F h K hK
  let _ : Countable (MvPolynomial ℕ K) := by
    let f : MvPolynomial ℕ K → ((ℕ →₀ ℕ) →₀ K) :=
      fun P ↦ ⟨P.support, P.coeff, fun _ ↦ mem_support_iff⟩
    apply Function.Injective.countable (f := f)
    intro P Q he
    apply MvPolynomial.ext
    intro m
    exact congrArg (fun c : (ℕ →₀ ℕ) →₀ K ↦ c m) he
  let V := fun P : {P : MvPolynomial ℕ K // P ≠ 0} ↦ {u | aeval (F u) P.1 ≠ 0}
  have hd : Dense (⋂ P, V P) :=
    dense_iInter_of_isOpen (fun P ↦ open_nonzero h.1 P.val)
      (fun P ↦ dense_nonzero h P.val P.property)
  refine hd.mono fun u hu ↦ algebraicIndependent_iff.mpr fun P he ↦ ?_
  by_contra hP
  exact Set.mem_iInter.mp hu ⟨P,hP⟩ he

end RokickiConstant.GapModel
