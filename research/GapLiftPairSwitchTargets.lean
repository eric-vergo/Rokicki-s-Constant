/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSwitchTargets

/-! # Places at which an extra binary contribution can move one step right -/

open Filter
namespace RokickiConstant.GapModel

/-- The amount sent from index n to index n+1 in units of the earlier index. -/
def sent (a : ℕ → ℕ) (s : ℕ → Bool) (n : ℕ) := if s n then a n else 0

def prev (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => d i

def switched (z a : ℕ → ℕ) (s : ℕ → Bool) (n : ℕ) :=
  z n + (a n - sent a s n) + 2 * prev (sent a s) n

/-- Positive reserves at arbitrarily late places give every higher base
a distinct response scale. The binary response is exactly constant. -/
def responseLaw : Prop :=
  ∀ z a : ℕ → ℕ, Summable (term z) → Summable (term a) →
    (∃ᶠ n in atTop, 0 < a n) →
    hasScales (fun s ↦ higherSum (switched z a s)) ∧
    ∀ s, HasSum (term (switched z a s)) ((∑' n, term z n) + ∑' n, term a n)

/-- Reserve before assigning a binary target. The same baseline works for
all switches at the chosen target. -/
def reserveLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ (a : ℕ → ℕ) (l r : ℝ), l < r ∧ Summable (term a) ∧
    (∃ᶠ n in atTop, 0 < a n) ∧ ∀ y ∈ Set.Icc l r,
    ∃ z, HasSum (term z) y ∧
    ∀ s, wheelOutput M N (switched z a s) (y + ∑' n, term a n)

end RokickiConstant.GapModel
