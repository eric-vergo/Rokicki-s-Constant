/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleWeightTargets

/-! # Rank doubling and an explicit threshold for incompatible bad lags -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

def small (f : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) (K : ℝ) : Prop :=
  ∃ a : ℕ, a ≤ 1 ∧ (d:ℝ) * f n d a ≤ K*n

def doubleLaw (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
    0 < d → (d:ℝ) ≤ (log n)^A →
      (∃ j ∈ ({d,2*d} : Finset ℕ), ∀ a : ℕ, a ≤ 1 → (1/6-η)*n ≤ (f n j a : ℝ)) ∧
      (∀ K : ℝ, 0 ≤ K → small f n d K →
        ∀ b : ℕ, b ≤ 1 → (1/2-η-2*K/d)*n ≤ (f n (2*d) b : ℝ))

def fifthLaw (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → K < 1/5 → ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ,
    0 < d → 0 < e → d ≤ 2*e → e ≤ 2*d → (d:ℝ) ≤ (log n)^A → (e:ℝ) ≤ (log n)^A →
    small f n d K → small f n e K → ¬ opposite d e

/-- Periodic model with positions of ones specified by their residue. -/
def digit (P : ℕ) (s : Finset ℕ) (i : ℕ) : ℕ := if i % P ∈ s then 1 else 0

def bitPair (P : ℕ) (s : Finset ℕ) (d a i : ℕ) : ℕ :=
  if digit P s i = a ∧ digit P s (i+d) = a then 1 else 0

/-- For every number of repetitions count only pairs wholly in the prefix. -/
def periodicBound (P : ℕ) (s : Finset ℕ) (z x y : ℕ) : Prop :=
  ∀ k a : ℕ, a ≤ 1 → ∀ d : ℕ, d ≤ 2 →
    let t := k * (if d = 0 then z else if d = 1 then x else y)
    let v := ∑ i ∈ range (k*P-d), bitPair P s d a i
    t-d ≤ v ∧ v ≤ t

def controlsLaw : Prop :=
  periodicBound 10 {2,3,5,6,9} 5 2 1 ∧ periodicBound 6 {2,4,5} 3 1 1

end RokickiConstant.MarkedMoments.Lag.Cycle
