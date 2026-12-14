/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Normal

/-! # Fixed-word frequencies under deletion of a zero-density set -/

open Filter Topology
namespace RokickiConstant.SparseDeletion

/-- The increasing indexing of the retained digits misses a zero-density set. -/
def Sparse (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ Tendsto (fun n ↦ ((s n - n : ℕ) : ℝ) / n) atTop (𝓝 0)

/-- Overlapping fixed-word frequencies among the first n starts. -/
noncomputable def frequency (d : ℕ → ℕ) {L : ℕ} (w : Fin L → ℕ) (n : ℕ) : ℝ :=
  (wordCount d w n : ℝ) / n

/-- The frequencies agree asymptotically at matching cutoffs. Thus every subsequence
of cutoffs gives the same limits, and normality transfers in both directions. -/
def transferLaw : Prop :=
  ∀ d s : ℕ → ℕ, Sparse s →
    (∀ (L : ℕ) (w : Fin L → ℕ),
      Tendsto (fun n ↦ frequency (d ∘ s) w n - frequency d w n) atTop (𝓝 0) ∧
      ∀ (t : ℕ → ℕ), StrictMono t → ∀ x : ℝ,
        (Tendsto (frequency (d ∘ s) w ∘ t) atTop (𝓝 x) ↔
         Tendsto (frequency d w ∘ t) atTop (𝓝 x))) ∧
    ∀ b, IsNormalSeq b (d ∘ s) ↔ IsNormalSeq b d

end RokickiConstant.SparseDeletion
