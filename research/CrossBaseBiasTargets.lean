/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseIrrationalityTargets

/-! # The real cross-base expression for distinct first failures -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- The real expression for the predicted class-three conditional probability. -/
noncomputable def distinctFailureBias (b : ℕ) : ℝ :=
  2 * (b - 1 : ℝ) / (b - 2 : ℝ) * (rokickiConstant - (b : ℝ) / 2 * rokickiConstantBase b)

/-- The original digit stream gives strict decrease and an explicit irrational bias
at every power-of-two radix at least four. -/
def distinctFailureBiasLaw : Prop :=
  (∀ k : ℕ, 2 ≤ k → Irrational (distinctFailureBias (2 ^ k)) ∧
    distinctFailureBias (2 ^ (k + 1)) < distinctFailureBias (2 ^ k) ∧
    distinctFailureBias (2 ^ k) < 1 / 2) ∧
  Tendsto (fun k : ℕ ↦ distinctFailureBias (2 ^ k)) atTop (𝓝 (2 * rokickiConstant - 1))

/-- The two independent geometric tails following the first 24 odd primes. -/
def distinctFailureQuarticInterval : Prop :=
  distinctFailureBias 4 ∈ Set.Icc (68053505983247 / 140737488355328 : ℝ)
    (4253345696817 / 8796093022208)

end RokickiConstant.CrossBase
