/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTripleTargets

/-! # Uniform anti-concentration of finite prime packets and infinite gap tails -/

open Filter Finset Real
namespace RokickiConstant
namespace PrimeTupleSelberg
open PNT

/-- All positive differences between distinct shifts. -/
def differences (T : Finset ℕ) : Finset ℕ :=
  (((T ×ˢ T).image fun z ↦ z.1 - z.2).erase 0)

/-- One bound for each fixed dimension, with no diameter restriction. -/
def movingTupleLaw : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ T : Finset ℕ, T.card = r →
      (primeCount (fun p ↦ ∀ t ∈ T, (p+t).Prime) X : ℝ) * log X ^ r ≤
        C * X * ∏ d ∈ differences T, tripleLoss d

end PrimeTupleSelberg
namespace GapCarry
open ErdosTailOrbit

/-- With a fixed positive number of gaps, any moving set of o(log N)
integer packet values contains only o(N) starts. -/
def thinPacketLaw : Prop :=
  ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, (S.card : ℝ) ≤ δ * log N →
      (((Ico N (2*N)).filter fun i ↦ blockNumerator i h ∈ S).card : ℝ) ≤ ε*N

open Classical in
/-- No interval of vanishing relative width can capture positive shell mass,
even if its center is chosen after seeing the whole sequence. -/
def movingTailLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
    (((Ico N (2*N)).filter fun i ↦ |gapTail i - t| ≤ δ * log N).card : ℝ) ≤ ε*N

end GapCarry
end RokickiConstant
