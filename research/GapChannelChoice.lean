/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelTargets
import Mathlib.Algebra.FreeAlgebra.Cardinality

/-! # Choosing independent values one coordinate at a time -/

open MeasureTheory
namespace RokickiConstant.GapModel
namespace Channel

variable (K : Subfield ℝ) (A : Set ℕ)

private lemma avoid [Countable K] {s : Set ℕ} (f : ℕ → ℝ) {l r : ℝ} (h : l < r) :
    ∃ y ∈ Set.Icc l r, Transcendental (Algebra.adjoin K (f '' s)) y := by
  let R := Algebra.adjoin K (f '' s)
  have hc : Countable R := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply (Algebra.cardinalMk_adjoin_le K (f '' s)).trans
    exact max_le (max_le Cardinal.mk_le_aleph0
      ((Set.to_countable s).image f).le_aleph0) le_rfl
  by_contra! he
  have hs : (Set.Icc l r).Countable := (Algebraic.countable R ℝ).mono fun x hx ↦
    by change IsAlgebraic R x; by_contra hv; exact he x hx hv
  have h₀ := hs.measure_zero volume
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at h₀
  linarith

def before (n : ℕ) : Set ℕ := {i | 2 ≤ i ∧ i ∉ A ∧ i < n}

def good (f : ℕ → ℝ) (b : ℕ) : Prop :=
  (b ∈ A → ∃ q : ℚ, f b = q ∧ Box.offGrid b q) ∧
    (b ∉ A → Transcendental (Algebra.adjoin K (f '' before A b)) (f b))

lemma good_congr {f g : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (h : ∀ k, 2 ≤ k → k ≤ b → f k = g k) :
    good K A f b ↔ good K A g b := by
  have hi : f '' before A b = g '' before A b := Set.image_congr fun i hi ↦ h i hi.1 hi.2.2.le
  unfold good
  rw [hi,h b hb le_rfl]

lemma independent {f : ℕ → ℝ} (h : ∀ b, 2 ≤ b → good K A f b) :
    AlgebraicIndepOn K f {b | 2 ≤ b ∧ b ∉ A} := by
  have hh (n : ℕ) : AlgebraicIndepOn K f (before A n) := by
    induction n with
    | zero =>
      rw [show before A 0 = ∅ by ext; simp [before]]
      exact algebraicIndependent_empty_type_iff.mpr (FaithfulSMul.algebraMap_injective K ℝ)
    | succ n ih =>
      by_cases hn : 2 ≤ n ∧ n ∉ A
      · have he : before A (n+1) = insert n (before A n) := by
          ext i
          simp only [before,Set.mem_ofPred_eq,Set.mem_insert_iff,Nat.lt_succ_iff,le_iff_lt_or_eq (a := i) (b := n)]
          grind
        rw [he]
        exact ih.insert ((h n hn.1).2 hn.2)
      have he : before A (n+1) = before A n := by
        ext i
        simp only [before,Set.mem_ofPred_eq]
        grind
      rwa [he]
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨n,hn⟩ := (ht.image Subtype.val).bddAbove
  let g : t → before A (n+1) := fun i ↦
    ⟨i.val.val,i.val.property.1,i.val.property.2,Nat.lt_succ_of_le (hn ⟨_,i.property,rfl⟩)⟩
  exact (hh (n+1)).comp g (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun i : before A (n+1) ↦ i.val) h)))

lemma choose_step [Countable K] (F : Code → ℕ → ℝ)
    (ht : ∀ b : ℕ, 2 ≤ b → ∀ d e, (∀ k ≤ b, d k = e k) → F d b = F e b)
    (b : ℕ) (hb : 2 ≤ b) (d : Code) {l r : ℝ} (hl : l < r)
    (hv : ∀ y ∈ Set.Icc l r, ∃ u, F (Function.update d b u) b = y) :
    ∃ u, good K A (F (Function.update d b u)) b := by
  by_cases ha : b ∈ A
  · obtain ⟨q,hq,hq'⟩ := Box.rat_choice hb hl
    obtain ⟨u,hu⟩ := hv q (Set.Ioo_subset_Icc_self hq)
    exact ⟨u,fun _ ↦ ⟨q,hu,hq'⟩,fun h ↦ (h ha).elim⟩
  obtain ⟨y,hy,hy'⟩ := avoid K (s := before A b) (F d) hl
  obtain ⟨u,hu⟩ := hv y hy
  refine ⟨u,fun h ↦ (ha h).elim,fun _ ↦ ?_⟩
  have he : F (Function.update d b u) '' before A b = F d '' before A b := by
    refine Set.image_congr fun i hi ↦ ht i hi.1 _ _ fun j hj ↦ ?_
    exact Function.update_of_ne (hj.trans_lt hi.2.2).ne _ _
  rwa [he,hu]

end Channel

end RokickiConstant.GapModel
