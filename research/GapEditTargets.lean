/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapTracking

/-! # Stability of centered prime packet tests under sparse gap edits -/

open Finset
namespace RokickiConstant.GapCarry

/-- Actual gaps, starting with 3−2. -/
noncomputable def gaps (n : ℕ) : ℕ := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n

/-- The centered test applied to an arbitrary integer gap stream. -/
noncomputable def packetSignal (g : ℕ → ℕ) (b n L : ℕ) : ℝ :=
  circleDist (∑ j ∈ range L, (b : ℝ) * g (n+j) / 2^(j+1))

/-- Count changed gaps on an extended shell, including one harmless right endpoint. -/
def changes (g h : ℕ → ℕ) (N L : ℕ) : ℕ :=
  ((Ico N (2*N+L)).filter (fun i ↦ g i ≠ h i)).card

/-- K may be taken to be the ceiling of the binary logarithm at each changed gap. -/
def packetEditLaw : Prop :=
  ∀ (g h : ℕ → ℕ) (b N L : ℕ) (K : ℕ → ℕ),
    (∀ i ∈ Ico N (2*N+L), |(b : ℝ) * (g i - (h i : ℝ))| ≤ 2^(K i)) →
    ∑ n ∈ Ico N (2*N), |packetSignal g b n L - packetSignal h b n L| ≤
      ∑ i ∈ (Ico N (2*N+L)).filter (fun i ↦ g i ≠ h i), min ((L : ℝ)/2) ((K i : ℝ)/2 + 1)

/-- A mismatch of centered means forces many actual gap edits when the edits are bounded. -/
def primeEditLaw : Prop :=
  ∀ (h : ℕ → ℕ) (b N L K : ℕ) (δ : ℝ),
    (∀ i ∈ Ico N (2*N+L), |(b : ℝ) * (gaps i - (h i : ℝ))| ≤ 2^K) →
    δ + (∑ n ∈ Ico N (2*N), packetSignal h b n L) / N ≤ centeredMean b N L →
    δ * N ≤ changes gaps h N L * ((K : ℝ)/2 + 1)

end RokickiConstant.GapCarry
