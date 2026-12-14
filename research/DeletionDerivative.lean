/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIndependenceTargets

/-! # Rational polynomial relations and changes in a single coordinate -/

open Filter Topology MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι : Type*} {x : ι → ℝ} {y : ℕ → ι → ℝ}

theorem eval_limit (h : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)))
    (P : MvPolynomial ι ℚ) :
    Tendsto (fun n ↦ aeval (y n) P) atTop (𝓝 (aeval x P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact tendsto_const_nhds
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.mul (h i)

private theorem difference_limit {z : ℕ → ι → ℝ}
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)))
    (hz : ∀ i, Tendsto (fun n ↦ z n i) atTop (𝓝 (x i)))
    (i : ι) (hm : ∀ n, z n i ≠ y n i ∧ ∀ j, j ≠ i → z n j = y n j)
    (P : MvPolynomial ι ℚ) :
    Tendsto (fun n ↦ (aeval (z n) P - aeval (y n) P) / (z n i - y n i))
      atTop (𝓝 (aeval x (pderiv i P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr fun n ↦ by ring
  | mul_X p j hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X]
    by_cases he : j = i
    · subst j
      rw [pderiv_X_self, map_one, mul_one]
      refine ((hp.mul (hz i)).add (eval_limit hy p)).congr fun n ↦ ?_
      have hd := sub_ne_zero.mpr (hm n).1
      field_simp
      ring
    · rw [pderiv_X_of_ne he, map_zero, mul_zero, add_zero]
      refine (hp.mul (hz j)).congr fun n ↦ ?_
      rw [(hm n).2 j he]
      ring

theorem pderiv_vanish (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)))
    (i : ι) (hm : ∃ᶠ n in atTop,
      y (n + 1) i ≠ y n i ∧ ∀ j, j ≠ i → y (n + 1) j = y n j)
    {P : MvPolynomial ι ℚ} (hP : ∀ᶠ n in atTop, aeval (y n) P = 0) :
    aeval x (pderiv i P) = 0 := by
  obtain ⟨t, ht, he⟩ := extraction_of_frequently_atTop hm
  have hu : Tendsto (fun n ↦ t n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ _) ht.tendsto_atTop
  have hl := difference_limit (x := x) (y := y ∘ t) (z := fun n ↦ y (t n + 1))
    (fun j ↦ (hy j).comp ht.tendsto_atTop) (fun j ↦ (hy j).comp hu) i he P
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu.eventually hP, ht.tendsto_atTop.eventually hP] with n hn hn'
  simp only [Function.comp_apply, hn, hn', sub_zero, zero_div]

private theorem degree_step (i : ι) {P : MvPolynomial ι ℚ} (h : 0 < P.totalDegree) :
    (pderiv i P).totalDegree < P.totalDegree := by
  apply Nat.lt_of_le_pred h
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hp := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index (by simp)] at hp
  exact Nat.le_pred_of_lt hp

private theorem constant_of_pderiv_zero (P : MvPolynomial ι ℚ)
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split
  · congr 1; exact ‹0 = m›.symm
  · have hm : m ≠ 0 := by exact Ne.symm ‹0 ≠ m›
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    have he := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h, Finsupp.sub_add_single_one_cancel
      (Finsupp.mem_support_iff.mp hi)] at he
    simpa [show ∀ a : ℕ, (a : ℚ) + 1 ≠ 0 from fun _ ↦ by positivity] using he.symm

theorem independent_of_vanishing
    (hy : ∀ i, Tendsto (fun n ↦ y n i) atTop (𝓝 (x i)))
    (hm : ∀ i, ∃ᶠ n in atTop,
      y (n + 1) i ≠ y n i ∧ ∀ j, j ≠ i → y (n + 1) j = y n j)
    (hv : ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → ∀ᶠ n in atTop, aeval (y n) P = 0) :
    AlgebraicIndependent ℚ x := by
  rw [algebraicIndependent_iff]
  intro P hP
  induction P using WellFounded.induction (measure totalDegree).wf with
  | h P ih =>
    have he : P = C (P.coeff 0) := by
      rcases Nat.eq_zero_or_pos P.totalDegree with h | h
      · exact totalDegree_eq_zero_iff_eq_C.mp h
      exact constant_of_pderiv_zero P fun i ↦ ih _ (degree_step i h)
        (pderiv_vanish hy i (hm i) (hv P hP))
    rw [he, aeval_C] at hP
    rw [he, (FaithfulSMul.algebraMap_injective ℚ ℝ) (hP.trans (map_zero _).symm), map_zero]

end RokickiConstant.SparseDeletion
