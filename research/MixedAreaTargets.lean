/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Data.Nat.Dist
import research.MixedClusterTargets

/-! # Quantitative consequences of the common-period obstruction -/

open Finset
namespace RokickiConstant.MixedPower

/-- Unsigned doubled area. -/
def doubleArea (u v w : ℕ × ℕ) : ℕ :=
  Nat.dist (u.1*v.2 + v.1*w.2 + w.1*u.2) (u.1*w.2 + v.1*u.2 + w.1*v.2)

/-- The power bound on the cardinality is uniform in the common period. -/
def mixedAreaLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : Finset (ℕ × ℕ), mixedPattern k F →
    F.card^7 ≤ 4^7*k^13 ∧ ∃ P : ℕ, k < P^7 ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, P ∣ doubleArea u v w ∧
        (doubleArea u v w = 0 ∨ k < doubleArea u v w ^ 7)

/-- The coordinate minima are at opposite vertices. Every side has an
unbounded difference in both coordinates as r grows. -/
def thinTriangleLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : Finset (ℕ × ℕ), mixedPattern k F → ∀ r : ℕ,
    (0,2*r+3) ∈ F → (r+1,r+1) ∈ F → (2*r+1,0) ∉ F

end RokickiConstant.MixedPower
