/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthFraction
import research.CrossBaseEighthExclusion

/-! # The coupled real readings realize the finite machine -/

namespace RokickiConstant.CrossBase.Eighth

variable {w u v : ℕ → ℕ} {s : ℤ}

/-- The two integer parts and the comparison of the two fractional parts. -/
noncomputable def state (U V : ℕ → ℝ) (i : ℕ) : State := ⟨rem (U i), rem (V i)⟩

noncomputable def cmp (U V : ℕ → ℝ) (i : ℕ) : Bool := decide (part (U i) < part (V i))

noncomputable def letter (w u v : ℕ → ℕ) (i : ℕ) : Letter :=
  ⟨lower u v i, lower w v i, lead (gap w v i)⟩

private theorem lower_iff (h : Third.Pair u v) (i : ℕ) :
    lower u v i = decide (rem (binaryTail v i) ≤ (parity i).toNat) := by
  have hr := (decompose (h.right i)).2
  unfold part at hr
  have he := h.third i
  rw [← parity_cast, ← lower_cast] at he
  have hu := h.left i
  cases hc : lower u v i
  · rw [hc] at he
    norm_num at he
    have ht : ((parity i).toNat : ℝ) < rem (binaryTail v i) := by linarith [hu.1, hr.2]
    simp [show ¬ rem (binaryTail v i) ≤ (parity i).toNat by
      exact not_le.mpr (by exact_mod_cast ht)]
  · rw [hc] at he
    norm_num at he
    have ht : (rem (binaryTail v i) : ℝ) < (parity i).toNat + 1 := by linarith [hu.2, hr.1]
    have hn : rem (binaryTail v i) < (parity i).toNat + 1 := by exact_mod_cast ht
    simp [show rem (binaryTail v i) ≤ (parity i).toNat by omega]

private theorem lower_gap (hw : ∀ i, binaryTail w i ∈ Set.Ioo 0 1) (i : ℕ) :
    lower w v i = decide (binaryTail v i < gap w v i) := by
  unfold gap
  cases lower w v i <;> simp <;> linarith [(hw i).1, (hw i).2]

private theorem local_rule (h : Third.Pair u v) (hw : ∀ i, binaryTail w i ∈ Set.Ioo 0 1)
    (g : Orbit (binaryTail v)) (f : Orbit (gap w v)) (i : ℕ) (a b : Bool)
    (ha : part (binaryTail v (i + 1)) = 2 * part (binaryTail v i) - a.toNat)
    (hb : part (gap w v (i + 1)) = 2 * part (gap w v i) - b.toNat) :
    let d := state (binaryTail v) (gap w v)
    let t := cmp (binaryTail v) (gap w v)
    d (i + 1) = advance (d i) a b ∧ t i = back a b (t (i + 1)) ∧
      letter w u v i = emit (d i) (parity i) b (t i) := by
  have hk := division g i ha
  have hl := division f i hb
  refine ⟨?_, compare_parts g f i ha hb, ?_⟩
  · simp [state, advance, hk.1, hl.1]
  · unfold letter
    rw [lower_iff h, lower_gap hw, compare_rems (g.unit i) (f.unit i), hl.2]
    rfl

theorem machine_of_coupled (h : Third.Pair u v) (hw : ∀ i, w i ≤ 1)
    (hi : ∀ i, binaryTail w i ∈ Set.Ioo 0 1) (hne : ∀ i, binaryTail w i ≠ binaryTail v i)
    (hs : s = 1 ∨ s = -1)
    (he : IntCongr (3 * binaryTail v 0) (s * (expansionTail 4 v 0 - expansionTail 4 w 0)))
    (hf : IntCongr (3 * (binaryTail v 0 - binaryTail w 0))
      (s * (expansionTail 4 v 0 - expansionTail 4 u 0))) :
    Machine (decide (s = -1)) (letter w u v) (state (binaryTail v) (gap w v))
      (cmp (binaryTail v) (gap w v)) := by
  have g : Orbit (binaryTail v) := ⟨h.right, fun i ↦ ⟨v i, by
    rw [binaryTail_succ h.hv]; push_cast; ring⟩⟩
  have f := gap_orbit hw h.hv hi h.right hne
  have hf' : IntCongr (3 * gap w v 0) (s * (expansionTail 4 v 0 - expansionTail 4 u 0)) := by
    obtain ⟨z, hz⟩ := hf
    refine ⟨z + 3 * (lower w v 0).toNat, ?_⟩
    unfold gap
    push_cast
    linarith
  have left := (sparse_gap hw h.hv hi h.right hne).parts hs g he
  have right := (sparse_third h).parts hs f hf'
  refine ⟨fun i ↦ ⟨(decompose (g.unit i)).1, (decompose (f.unit i)).1⟩, ?_, ?_⟩
  · intro i
    have ht := local_rule h hi g f (2 * i) _ _ (left i).1 (right i).1
    rw [show parity (2 * i) = false by simp [parity]] at ht
    exact ht
  · intro i
    have ha := (left i).2
    have hb := (right i).2
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega] at ha hb
    have ht := local_rule h hi g f (2 * i + 1) _ _ ha hb
    rw [show parity (2 * i + 1) = true by simp [parity],
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at ht
    exact ht

end RokickiConstant.CrossBase.Eighth

#print axioms RokickiConstant.CrossBase.Eighth.machine_of_coupled
