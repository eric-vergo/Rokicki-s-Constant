/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapInnovationTargets

/-! # A finite reference model for the conditional two-gap budget -/

open Filter Finset
namespace RokickiConstant.GapCarry

/-- The coefficient 4 preserves the low two bits of each sample. -/
def modelValue (W k b a : ℕ) := 6+4*((k+2)*W+a)+2*b

noncomputable def modelBucket (x : ℝ) (W k b : ℕ) :=
  ∑ j ∈ range W, geometricPair x (6+4*(k*W+j)+2*b)

noncomputable def modelMass (x : ℝ) (W K : ℕ) :=
  ∑ k ∈ range K, ∑ b ∈ range 2, modelBucket x W k b

/-- Move samples two buckets forward and refresh the residue inside each bucket. -/
noncomputable def modelLaw {W : ℕ} (x : ℝ) (K : ℕ) (w : ℕ → Fin W → ℝ)
    (k b : ℕ) (a : Fin W) := modelBucket x W k b * w b a / modelMass x W K

/-- Finite probability laws with a weighted residue tilt attain the budget.
No assertion about prime frequencies is part of this benchmark. -/
def wheelModelLaw : Prop :=
  ∀ W : ℕ, 0 < W → ∀ x : ℝ, 300*(W:ℝ) ≤ x →
    ∀ᶠ K : ℕ in atTop, ∀ w : ℕ → Fin W → ℝ,
      (∀ b a, 0 ≤ w b a) → (∀ b, ∑ a, w b a = 1) →
      (∀ b, W*∑ a, (w b a)^2 ≤ (6/5:ℝ)) →
      (∀ k b, b < 2 → ∀ a, 0 ≤ modelLaw x K w k b a) ∧
      (∑ k ∈ range K, ∑ b ∈ range 2, ∑ a, modelLaw x K w k b a) = 1 ∧
      (∑ k ∈ range K, ∑ b ∈ range 2, ∑ a : Fin W,
        (modelLaw x K w k b a)^2 / geometricPair x (modelValue W k b a.val)) ≤ 5/4

/-- Product of the local distributions of a sum of two independent nonzero
residues, translated and rescaled by a unit. The exceptional class is z. -/
noncomputable def unitPairWeight {ℓ : ℕ} (z y : Fin ℓ) : ℝ :=
  if y = z then 1/((ℓ:ℝ)-1) else ((ℓ:ℝ)-2)/((ℓ:ℝ)-1)^2

def wheelTiltLaw : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
    ∀ z : (p : P) → Fin p.val,
      let w (y : (p : P) → Fin p.val) := ∏ p : P, unitPairWeight (z p) (y p)
      (∀ y, 0 ≤ w y) ∧ (∑ y, w y) = 1 ∧ (∏ p : P, (p.val:ℝ))*∑ y, (w y)^2 ≤ 6/5

end RokickiConstant.GapCarry
