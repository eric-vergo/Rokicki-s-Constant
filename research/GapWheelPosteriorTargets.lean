/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelModelTargets
import Mathlib.Data.Nat.ChineseRemainder

/-! # Conditional wheel mixtures and positive lifts -/

open Finset
namespace RokickiConstant.GapCarry

abbrev WheelState (P : Finset ℕ) := (p : P) → Fin p.val

def wheelSize (P : Finset ℕ) := ∏ p : P, p.val

def wheelMap {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (a : Fin (wheelSize P)) (p : P) : Fin p.val :=
  ⟨a.val % p.val,Nat.mod_lt _ (hP _ p.property).1.pos⟩

/-- Conditional on a history, the exceptional classes may have an arbitrary posterior.
The local future-pair law at each state is the fixed product model. -/
noncomputable def posteriorWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (π : WheelState P → ℝ) (a : Fin (wheelSize P)) :=
  ∑ z, π z * ∏ p : P, unitPairWeight (z p) (wheelMap hP a p)

def posteriorLaw : Prop :=
  ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p),
    ∀ π : WheelState P → ℝ, (∀ z, 0 ≤ π z) → (∑ z, π z) = 1 →
      let w := posteriorWeight hP π
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ wheelSize P * ∑ a, (w a)^2 ≤ (6/5:ℝ)

def modelLiftLaw : Prop :=
  ∀ W : ℕ, Odd W → ∀ p g z n B C : ℕ, 0 < g → 0 < z → Even g → Even z → Even n →
    2*g+z+4*W ≤ n → n ≤ 2*g+z+12*W → n+2*p ≡ B+C [MOD W] →
    ∃ u v : ℕ, g ≤ u ∧ u < g+2*W ∧ z ≤ v ∧ v ≤ z+12*W ∧ Even u ∧ Even v ∧
      2*u+v = n ∧ p+u ≡ B [MOD W] ∧ p+u+v ≡ C [MOD W]

end RokickiConstant.GapCarry
