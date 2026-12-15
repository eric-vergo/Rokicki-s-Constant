/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCoverTargets

/-! # Information in the integer part and coarser quantizations of the prime tail -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Number of samples in a specified bin. -/
def shellFrequency (N : ℕ) (Y : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Ico N (2*N)).filter fun i ↦ Y i = j).card

/-- Shannon entropy in nats, under uniform sampling of the index in [N,2N).
Only occupied bins occur in the sum. -/
noncomputable def shellEntropy (N : ℕ) (Y : ℕ → ℕ) : ℝ :=
  (∑ j ∈ (Ico N (2*N)).image Y, (shellFrequency N Y j : ℝ) *
    log ((N:ℝ) / shellFrequency N Y j)) / N

/-- The bin width can vary with the shell from one up to o(log N). -/
def tailEntropyLaw : Prop :=
  ∀ w : ℕ → ℝ, (∀ᶠ N in atTop, 1 ≤ w N) →
    Tendsto (fun N : ℕ ↦ log N / w N) atTop atTop →
    Tendsto (fun N ↦ shellEntropy N (fun i ↦ ⌊gapTail i / w N⌋₊) /
      log (log N / w N)) atTop (𝓝 1)

/-- Information in the integer part of the unscaled true tail. -/
def integerEntropyLaw : Prop :=
  Tendsto (fun N : ℕ ↦ shellEntropy N (fun i ↦ ⌊gapTail i⌋₊) /
    log (log N)) atTop (𝓝 1)

end RokickiConstant.GapCarry
