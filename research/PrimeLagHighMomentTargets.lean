/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorEventTargets
import research.PrimeLagHighGlobalTargets
import research.PrimeLagBandAnchorTargets

/-! # Uniform estimates for the two regimes of offset multiplicity -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open PrimeTupleSelberg

variable {m l : ℕ}

/-- Positive on distinct positive offsets. Diagonal entries record possible pins. -/
def witness (x : Fin m → ℕ) (i : Fin m × Fin m) :=
  if i.1 = i.2 then x i.1 else Nat.dist (x i.1) (x i.2)

def witnessProd (x : Fin m → ℕ) := ∏ i, witness x i

def witnessLaw (m k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
    ∑ x ∈ assignments m H, (if Function.Injective x then tripleLoss (witnessProd x)^k else 0) ≤
      C * (H:ℝ)^m

def mult (σ : Fin l → Fin m) (j : Fin m) := #{i | σ i = j}

noncomputable def multiplicitySum (y H : ℕ) (σ : Fin l → Fin m) :=
  ∑ x ∈ assignments m H, (if Function.Injective x then signedTerm (mult σ) x else 0) *
    jointMean y σ x

/-- For m at most r use absolute estimates with no height loss.
Otherwise at most r−1 logarithms of the depth occur. -/
def multiplicityBound (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ y H : ℕ, 2 ≤ y → 2 ≤ H →
    ∀ m : ℕ, ∀ σ : Fin (2*r) → Fin m, Function.Surjective σ →
      |multiplicitySum y H σ| ≤ C * (log y)^(2*r-m) *
        (if m ≤ r then (H:ℝ)^m else (H:ℝ)^r * (log H)^K)

/-- Unit average in the shell before passage to actual prime anchors. -/
def completeMoment (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ y H : ℕ, 2 ≤ y → 2 ≤ H →
    |∑ a ∈ assignments (2*r) H, (∏ i, turnRe (a i)) * anchorMean y a| ≤
      C * ((1+log y)^r * (H + (1+log y))^r +
        (H:ℝ)^r * (1+log y)^(r-1) * (log H)^K)

end RokickiConstant.MarkedMoments.Lag.Band.High
