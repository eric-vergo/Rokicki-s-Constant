/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.RaceLogTargets

/-! # Equal digits at varying lags in a shell of odd primes -/

open Finset Real Filter Topology
namespace RokickiConstant.MarkedMoments

/-- Both zero-based odd-prime indices belong to [n,2n). -/
noncomputable def lagCount (n d a : ℕ) : ℕ :=
  #{i ∈ Ico n (2*n-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a}

/-- The same positive constant works for every fixed power of the logarithm. -/
def primeLagLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
    0 < d → (d : ℝ) ≤ (log n)^A → ∀ a : ℕ, a ≤ 1 →
    c * n ≤ (d : ℝ)^4 * lagCount n d a

/-- Physical window width for a lag in prime indices. -/
noncomputable def lagWidth (n d : ℕ) := ⌈256 * (d : ℝ)^2 * log n⌉₊

/-- Total equal-pair count before distinguishing the two signs. -/
noncomputable def lagMatches (n d : ℕ) : ℕ :=
  #{i ∈ Ico n (2*n-d) | rokickiDigit i = rokickiDigit (i+d)}

/-- One finite inequality for any window, with a cutoff on the prime count. -/
def lagCapLaw : Prop :=
  ∀ (s : Finset ℕ) (D M F : ℕ → ℝ) (d T : ℝ), 0 ≤ d → 0 < T →
    (∀ i ∈ s, 0 ≤ F i ∧ |D i| ≤ M i ∧ |D i| ≤ d + F i) →
    T * ∑ i ∈ s, D i ^ 2 ≤ T * s.card * d^2 +
      2 * T^2 * ∑ i ∈ s, F i + ∑ i ∈ s, M i ^ 3

/-- A large short-race energy forces many equal pairs at the chosen lag. -/
def lagEnergyLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → 32*d^2 ≤ n →
    (lagWidth n d : ℝ) * n / 4 ≤ shellEnergy n (lagWidth n d) →
    c * n ≤ (d : ℝ)^4 * lagMatches n d

/-- The unweighted prime discrepancy on the exact shell at level one third. -/
def lagProgressions : Prop :=
  ∃ V : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
    primeMeanError ⌊(n : ℝ) ^ ((1:ℝ)/3)⌋₊ 1 (oddPrime n) (oddPrime (2*n)) (V n)) ∧
    ∀ A : ℕ, Tendsto (fun n : ℕ ↦ (log n)^A * V n / n) atTop (𝓝 0)

end RokickiConstant.MarkedMoments
