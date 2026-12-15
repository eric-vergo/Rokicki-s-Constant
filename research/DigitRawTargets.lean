/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitSignedTargets
import research.DigitTurnLimitTargets

/-! # Uncentered products from sparse orders -/

open Filter Topology Real Finset
namespace RokickiConstant.Angular
open GapWords

noncomputable def rawBit (x : ℕ → Bit) (n : ℕ) : ℝ := ((x n).val : ℝ)

def rawOrder (F : ℂ → ℂ) (m : ℕ) : Prop :=
  ∀ J : Finset ℕ, 0 ∈ J → J.card = m →
    Tendsto (productMode F J) (𝓝[<] 1) (𝓝 ((1/2:ℂ)^m))

def rawTests (S : Set ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ m ∈ S, 2 ≤ m → rawOrder F m

def rawClassificationLaw : Prop :=
  ∀ S : Set ℕ, (∀ k : ℕ, ∃ m ∈ S, k ≤ m) ↔
    ∀ x : ℕ → Bit, Normal x ↔ rawTests S (weightedSeries (rawBit x))

def primeRawLaw : Prop :=
  ∀ S : Set ℕ, (∀ k : ℕ, ∃ m ∈ S, k ≤ m) →
    (rokickiConstant.IsNormal 2 ↔ rawTests S digitSeries)

def primeDescentLaw : Prop :=
  ∀ m : ℕ, 2 ≤ m → rawOrder digitSeries m →
    ∀ j : ℕ, 0 < j → j ≤ m → rawOrder digitSeries j

end RokickiConstant.Angular
