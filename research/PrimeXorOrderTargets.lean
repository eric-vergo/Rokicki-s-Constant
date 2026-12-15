/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorBridgeTargets

/-! # Which orders of signs detect every nonnormal binary stream? -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- Retain precisely the specified cardinalities of the surviving sign support.
The two translates can overlap, including complete overlap on the diagonal. -/
noncomputable def selected (S : Set ℕ) (x : ℕ → Bit) (L m : ℕ) (I : Finset ℕ) : ℝ := by
  classical
  exact (∑ i ∈ range L, ∑ j ∈ range L,
    if (shift I i ∆ shift I j).card ∈ S then
      character x I (m+i) * character x I (m+j) else 0) / (L:ℝ)^2

/-- Keep the odd-prime positions fixed and let the marks range over binary streams. -/
noncomputable def orderScore (S : Set ℕ) (x : ℕ → Bit) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ∑ m ∈ range n, weight N m n *
    ∑ r ∈ Ioc 0 (depth N), (1/4:ℝ)^r *
      ∑ J ∈ (range r).powerset with J.Nonempty,
        selected S x (depth N) m (J ∆ shift J (n-m))) / N

/-- Exact classification, with the order set fixed before the binary stream. -/
def orderLaw : Prop :=
  ∀ S : Set ℕ, (∀ x : ℕ → Bit, Normal x ↔ Tendsto (orderScore S x) atTop (𝓝 0)) ↔
    ∀ d : ℕ, 0 < d → ∃ k ∈ S, 0 < k ∧ d ∣ k

end RokickiConstant.PrimeXor
