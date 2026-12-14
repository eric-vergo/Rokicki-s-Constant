/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapMeanScale

/-! # Binary switches versus tests on finite prime packets -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Binary suffix with the terminating convention for dyadic values. -/
noncomputable def suffix (b n : ℕ) : ℝ := Int.fract (2^n * (b * primeSeries))

/-- Opposite leading bits of the suffix. -/
def switch (b n : ℕ) : Prop := suffix b n ∈ Set.Ico (1/4 : ℝ) (3/4)

open Classical in
noncomputable def switches (b N : ℕ) : ℕ := ((Ico N (2*N)).filter (switch b)).card

/-- Count centered distances at least 1/q, from integers only. -/
noncomputable def hits (q b N L : ℕ) : ℕ :=
  ((Ico N (2*N)).filter (fun n ↦
    2^L ≤ q * min (carryResidue b n L) (2^L - carryResidue b n L))).card

/-- Sum of all local comparison errors, without normalization by N. -/
noncomputable def budget (b N L : ℕ) : ℝ :=
  b * (primeTail (2*N+L) - primeTail (N+L)) / 2^L

/-- No boundary band is needed for the comparison at the lower threshold. -/
def sparseSwitchLaw : Prop :=
  ∀ b N L : ℕ, (switches b N : ℝ) ≤ hits 8 b N L + 8 * budget b N L ∧
    (hits 8 b N L : ℝ) ≤ 3 * switches b N + 16 * budget b N L + 6

/-- A dyadic boundary band has few visits by the doubling map itself. -/
def switchTrackingLaw : Prop :=
  ∀ b N L k : ℕ, 0 < k →
    |(switches b N : ℝ) - hits 4 b N L| ≤
      1 + (N : ℝ) / k + 2^(k+3) * budget b N L

end RokickiConstant.GapCarry
