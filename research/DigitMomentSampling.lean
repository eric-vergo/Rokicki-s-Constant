/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitMomentTargets
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.CardEmbedding

/-! # Averaging over tuples of distinct remote offsets -/

open Filter Topology Finset
namespace RokickiConstant.Angular.Raw

noncomputable def avg (f : ℕ → ℝ) (N : ℕ) := (∑ n ∈ range N, f n) / (N:ℝ)
noncomputable def anchor (a : ℕ → ℝ) (J : Finset ℕ) (n : ℕ) := ∏ j ∈ J, a (n+j)
noncomputable def localAvg (a : ℕ → ℝ) (R M n : ℕ) :=
  (∑ i : Fin M, a (n+(R+i.val))) / (M:ℝ)
noncomputable def mixed (a : ℕ → ℝ) (J : Finset ℕ) (R k M N : ℕ) :=
  avg (fun n ↦ anchor a J n * localAvg a R M n ^ k) N
noncomputable def sample (a : ℕ → ℝ) (J : Finset ℕ) (R : ℕ) {k M : ℕ} (g : Fin k → Fin M)
    (n : ℕ) := anchor a J n * ∏ i, a (n+(R+(g i).val))

theorem sample_expand (a : ℕ → ℝ) (J : Finset ℕ) (R k M N : ℕ) :
    mixed a J R k M N = (∑ g : Fin k → Fin M, avg (sample a J R g) N) / (M:ℝ)^k := by
  simp only [mixed,avg,localAvg,sample,div_pow,Fintype.sum_pow,← mul_div_assoc,mul_sum,
    ← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem sample_limit {a : ℕ → ℝ} {J : Finset ℕ} {R k M : ℕ} (hr : ∀ j ∈ J, j < R)
    (h : moment a (J.card+k)) {g : Fin k → Fin M} (hg : Function.Injective g) :
    Tendsto (avg (sample a J R g)) atTop (𝓝 1) := by
  let u := fun i ↦ R + (g i).val
  have hu : Function.Injective u := fun _ _ he ↦ hg (Fin.ext (Nat.add_left_cancel he))
  let I := univ.image u
  have hd : Disjoint J I := by
    apply disjoint_left.mpr
    intro j hj hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact (not_lt_of_ge (Nat.le_add_right _ _)) (hr _ hj)
  have hc : (J ∪ I).card = J.card+k := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ hu,card_univ,Fintype.card_fin]
  have ht := h _ hc
  simp_rw [prod_union hd,I,prod_image (Set.injOn_of_injective hu)] at ht
  exact ht

theorem anchor_bounds {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2)
    (J : Finset ℕ) (n : ℕ) :
    0 ≤ anchor a J n ∧ anchor a J n ≤ 2^J.card := by
  refine ⟨prod_nonneg fun _ _ ↦ (ha _).1,?_⟩
  simpa [anchor] using prod_le_prod₀ (s := J) (f := fun i ↦ a (n+i)) (g := fun _ ↦ (2:ℝ))
    (fun _ _ ↦ (ha _).1) (fun _ _ ↦ (ha _).2)

theorem sample_bounds {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2)
    (J : Finset ℕ) (R : ℕ) {k M : ℕ} (g : Fin k → Fin M) (N : ℕ) :
    0 ≤ avg (sample a J R g) N ∧ avg (sample a J R g) N ≤ 2^(J.card+k) := by
  have hp (n : ℕ) : sample a J R g n ≤ 2^(J.card+k) := by
    rw [pow_add]
    apply mul_le_mul (anchor_bounds ha J n).2 _ (prod_nonneg fun _ _ ↦ (ha _).1) (by positivity)
    simpa using prod_le_prod₀ (s := univ) (f := fun i ↦ a (n+(R+(g i).val))) (g := fun _ ↦ (2:ℝ))
      (fun _ _ ↦ (ha _).1) (fun _ _ ↦ (ha _).2)
  unfold avg
  refine ⟨div_nonneg (sum_nonneg fun n _ ↦ mul_nonneg (anchor_bounds ha J n).1
    (prod_nonneg fun _ _ ↦ (ha _).1)) (by positivity),?_⟩
  have hh := sum_le_sum (s := range N) fun n _ ↦ hp n
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
  by_cases hn : N = 0
  · simp [hn]
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr hh

end RokickiConstant.Angular.Raw
