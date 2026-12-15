/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderTargets
import research.SparseWalshTargets

/-! # From retained sign orders to whole squares -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- Keep the square exactly when two disjoint copies would have a retained order. -/
noncomputable def whole (S : Set ℕ) (x : ℕ → Bit) (L m : ℕ) (I : Finset ℕ) : ℝ := by
  classical
  exact if 2*I.card ∈ S then ((∑ i ∈ range L, character x I (m+i)) / L) ^ 2 else 0

/-- The shift-pair filtering error is uniform in the locations of the offsets. -/
def maskLossLaw : Prop :=
  ∀ (S : Set ℕ) (x : ℕ → Bit) (L m : ℕ) (I : Finset ℕ), 0 < L →
    |selected S x L m I - whole S x L m I| ≤ (I.card:ℝ)^2 / L

noncomputable def wholeScore (S : Set ℕ) (x : ℕ → Bit) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ∑ m ∈ range n, weight N m n *
    ∑ r ∈ Ioc 0 (depth N), (1/4:ℝ)^r *
      ∑ J ∈ (range r).powerset with J.Nonempty,
        whole S x (depth N) m (J ∆ shift J (n-m))) / N

/-- The error goes to zero unconditionally on the actual prime positions. -/
def orderApproxLaw : Prop :=
  ∀ (S : Set ℕ) (x : ℕ → Bit),
    Tendsto (fun N ↦ orderScore S x N - wholeScore S x N) atTop (𝓝 0)

/-- Sufficiency in the classification of retained sign orders. -/
def orderSufficientLaw : Prop :=
  ∀ S : Set ℕ, meetsMultiples S → ∀ x : ℕ → Bit,
    Normal x ↔ Tendsto (orderScore S x) atTop (𝓝 0)

end RokickiConstant.PrimeXor
