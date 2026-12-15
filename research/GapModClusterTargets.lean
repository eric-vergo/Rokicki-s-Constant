/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModTargets

/-! # A local obstruction independent of the number of edits -/

open Filter Real MeasureTheory
namespace RokickiConstant.GapModel
namespace MovingMod

/-- One common divisor through each compressed block. The thresholds
allow logarithmic displacement by any fixed multiple. -/
def clustered (Q : ℕ → ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ᶠ k : ℕ in atTop, ∃ n q : ℕ, k ≤ n ∧ 0 < q ∧
    (∀ i : Fin k, q ∣ Q (n+i)) ∧ log (n+(k:ℝ)) ≤ (11/10:ℝ)^k ∧
    8*((primes (n+k):ℝ)-primes n+2*A*log (n+(k:ℝ))+q) ≤ (q:ℝ)*k

/-- There is no restriction on the number of changes. -/
def localLaw : Prop :=
  ∀ Q : ℕ → ℕ, clustered Q → volume {y | ∃ x : ℕ → ℕ, StrictMono x ∧
    HasSum (term x) y ∧ (∀ᶠ i in atTop, x i ≡ primes i [MOD Q i]) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, |(x i:ℝ)-primes i| ≤ A*log i} = 0

end MovingMod

end RokickiConstant.GapModel
