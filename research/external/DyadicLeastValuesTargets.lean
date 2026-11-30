/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge
import research.RelativePrimeDensity
import research.DyadicSplittingTargets
import research.CrossBaseBiasTargets

/-! # Genuine joint least-nonresidue densities in the dyadic tower -/

open Filter Erdos980
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

/-- Eligibility for comparing the least nonsquare and least 2ᵏ-th power nonresidue
at one prime modulus. Each value of k defines its own population. -/
def eligibleAt (k P : ℕ) : Prop :=
  P.Prime ∧ P % (2^k) = 1 ∧ ∃ a : ZMod P, a^(2^k) = 2

/-- A prime has distinct first failures when its genuine least higher nonresidue
strictly precedes its genuine least quadratic nonresidue. -/
def strictAt (k P : ℕ) : Prop :=
  leastKthPowerNonresidue (2^k) P < leastKthPowerNonresidue 2 P

/-- The class-three nonsquare event at the genuine least positive nonresidue. -/
def classThree (P : ℕ) : Prop := leastKthPowerNonresidue 2 P % 4 = 3

/-- Natural proportions on the specified higher-power eligible population. -/
def leastValueBiasLaw (k : ℕ) : Prop :=
  let b : ℝ := (2^k : ℕ)
  RelativePrimeDensity.HasDensity (eligibleAt k) classThree Real.rokickiConstant ∧
  RelativePrimeDensity.HasDensity (eligibleAt k) (strictAt k) ((b-2)/(2*(b-1))) ∧
  Tendsto (fun X ↦ (RelativePrimeDensity.count (eligibleAt k) (fun P ↦ classThree P ∧ strictAt k P) X : ℝ) /
    RelativePrimeDensity.count (eligibleAt k) (strictAt k) X) atTop
    (𝓝 (CrossBase.distinctFailureBias (2^k)))

end RokickiConstant.DyadicNonresidue
