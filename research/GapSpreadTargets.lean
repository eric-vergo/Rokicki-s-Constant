/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapThreshold

/-! # Relative spread of long gaps over preceding signatures -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

noncomputable def visits (N L s : ℕ) : Finset ℕ :=
  (Ico N (2*N)).filter (signature · L = s)

/-- Count visits to s followed immediately by a gap strictly greater than 2a. -/
noncomputable def longHits (N L s : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ visits N L s, if a < (blockNumerator (i+L) 1 : ℝ) / 2 then 1 else 0

noncomputable def hitTotal (N L : ℕ) (a : ℝ) : ℝ :=
  ∑ s ∈ range (2^L), longHits N L s a

/-- Total variation between the signature distributions at hits and at all visits.
Interpret as a distance only when there is at least one hit. -/
noncomputable def hitVariation (N L : ℕ) (a : ℝ) : ℝ :=
  (∑ s ∈ range (2^L), |longHits N L s a - hitTotal N L a / N * (visits N L s).card|) /
    (2 * hitTotal N L a)

/-- Cap the number of hits at an arbitrary multiple of each class size. -/
def spreadLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L : ℕ, ∀ a η : ℝ, 0 < a → 0 ≤ η →
    ∑ s ∈ range (2^L), min (η * (visits N L s).card) (longHits N L s a) ≤
      max (η / a) (q.den / (2:ℝ)^L) * (primeTail (2*N+L) - primeTail (N+L))

/-- Exact cost with the observed hit rate as the cap. -/
def variationLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L : ℕ, 0 < N → ∀ a : ℝ,
    0 < a → 0 < hitTotal N L a →
    hitTotal N L a * (1 - hitVariation N L a) ≤
      max (hitTotal N L a / N / a) (q.den / (2:ℝ)^L) *
        (primeTail (2*N+L) - primeTail (N+L))

end RokickiConstant.GapCarry
