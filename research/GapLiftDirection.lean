/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSwitchTargets

/-! # The slowest-changing variable of a polynomial on a switching family -/

open Filter Topology MvPolynomial
namespace RokickiConstant.GapModel

namespace Scales

variable {K : Subfield ℝ}

private lemma difference {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {i : ℕ}
    (hy : ∀ j, Tendsto (fun n ↦ y n j) atTop (𝓝 (x j)))
    (hd : ∀ j, Tendsto (fun n ↦ (y n j - x j) / d n)
      atTop (𝓝 (if i = j then (1:ℝ) else 0))) (P : MvPolynomial ℕ K) :
    Tendsto (fun n ↦ (aeval (y n) P - aeval x P) / d n)
      atTop (𝓝 (aeval x (pderiv i P))) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr fun n ↦ by ring
  | mul_X p j hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X]
    have hj : aeval x (pderiv i (X j : MvPolynomial ℕ K)) = if i = j then 1 else 0 := by
      by_cases he : j = i
      · subst j; simp
      · rw [pderiv_X_of_ne he,map_zero,ite_eq_right (Ne.symm he)]
    rw [hj]
    exact ((hp.mul (hy j)).add ((hd j).const_mul (aeval x p))).congr fun n ↦ by ring

lemma first_derivative {T : Type} [TopologicalSpace T] {F : T → ℕ → ℝ}
    (h : hasScales F) {U : Set T} (ho : IsOpen U) {P : MvPolynomial ℕ K}
    (hp : ∀ u ∈ U, aeval (F u) P = 0) {i : ℕ} (hi : ∀ j ∈ P.vars, i ≤ j)
    (u : T) (hu : u ∈ U) : aeval (F u) (pderiv i P) = 0 := by
  obtain ⟨v,hv,hn,hr⟩ := h.2 u
  let y (n j : ℕ) := if i ≤ j then F (v n) j else F u j
  let d (n : ℕ) := F (v n) i - F u i
  have hy (j) : Tendsto (fun n ↦ y n j) atTop (𝓝 (F u j)) := by
    by_cases hj : i ≤ j
    · simp only [y,ite_eq_left hj]
      exact (((continuous_apply j).comp h.1).tendsto u).comp hv
    · simp [y,hj]
  have hd (j) : Tendsto (fun n ↦ (y n j - F u j) / d n)
      atTop (𝓝 (if i = j then (1:ℝ) else 0)) := by
    rcases lt_trichotomy i j with hj|rfl|hj
    · simpa only [y,d,ite_eq_left hj.le,ite_eq_right hj.ne] using hr i j hj
    · simp only [y,le_refl,↓reduceIte]
      exact tendsto_const_nhds.congr fun n ↦ (div_self (sub_ne_zero.mpr (hn n _))).symm
    · simp [y,not_le.mpr hj,hj.ne']
  refine tendsto_nhds_unique (difference hy hd P) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hv.eventually (ho.mem_nhds hu)] with n hn'
  have he : aeval (y n) P = aeval (F (v n)) P := by
    rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j hj _ ↦ ite_eq_left (hi j hj)) rfl
  simp [he,hp u hu,hp _ hn']

lemma smaller {i : ℕ} {P : MvPolynomial ℕ K} (hi : i ∈ P.vars) :
    pderiv i P ≠ 0 ∧ (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  constructor
  · intro he
    have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [he,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hmi),
      AddMonoidAlgebra.coeff_zero] at hc
    have hn (n : ℕ) : (n:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_ne_zero (mem_support_iff.mp hm) (hn _)) hc.symm
  · have hn : 0 < P.totalDegree := by
      by_contra! h
      rw [vars_eq_empty_iff_eq_C.mpr (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h))]
        at hi
      exact Finset.notMem_empty i hi
    apply Nat.lt_of_le_pred hn
    apply Finset.sup_le
    intro t ht
    rw [mem_support_iff, coeff_pderiv] at ht
    have hp := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index (by simp)] at hp
    exact Nat.le_pred_of_lt hp

end Scales

end RokickiConstant.GapModel
