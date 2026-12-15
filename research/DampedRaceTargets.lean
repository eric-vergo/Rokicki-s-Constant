/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothedMomentTransfer

/-! # Two fixed weights for the signed short prime race -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

/-- One sign per odd prime, with an arbitrary fixed finite set of offsets.
The offsets may reach beyond the sample. -/
noncomputable def marked (J : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ j ∈ J, raceSign (m + j)

/-- Every integer translate is counted. Both anchor primes are among the first N.
The lag k+1 skips k primes. -/
noncomputable def lag (J : Finset ℕ) (N k : ℕ) : ℝ :=
  let H := (Nat.log 2 N + 1) ^ 2
  (∑ m ∈ range (N - (k + 1)), (overlap H m (m + (k + 1)) : ℝ) *
    (marked J m * marked J (m + (k + 1)))) / (H * (N : ℝ))

/-- Normalized off-diagonal term with a fixed weight per index step. -/
noncomputable def race (J : Finset ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, t ^ (k + 1) * lag J N k

/-- Both damped energies are asymptotically at least their diagonal. -/
def lower : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    -ε ≤ race J (1/3) N ∧ -ε ≤ race J (-1/3) N

/-- Every finite nonempty marking is tested, at just one positive weight. -/
def cancellation : Prop :=
  ∀ J : Finset ℕ, J.Nonempty → Tendsto (race J (1/3)) atTop (𝓝 0)

/-- Two one-sided estimates, or a two-sided estimate at one weight, characterize
binary normality of the original value. -/
def dampedRaceLaw : Prop :=
  (rokickiConstant.IsNormal 2 ↔ lower) ∧ (rokickiConstant.IsNormal 2 ↔ cancellation)

end RokickiConstant.DampedRace
