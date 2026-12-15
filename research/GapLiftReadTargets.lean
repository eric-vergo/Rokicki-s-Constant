/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheelTargets
import RokickiConstant.General.ResidueConstant
import RokickiConstant.General.ResidueRuns

/-! # All-index rational residue weights on a critical replacement -/

open Filter
namespace RokickiConstant.GapModel

/-- Read every entry, beginning at index zero, including nonunits modulo m. -/
noncomputable def allReading (x : ℕ → ℕ) (m b : ℕ) (w : ℕ → ℚ) : ℝ :=
  ∑' i : ℕ, (w (x i % m) : ℝ) / b^(i+1)

/-- One cutoff per modulus works for every integer base and every rational weight. -/
def allReadingLaw : Prop :=
  ∀ {M N : ℕ} {x : ℕ → ℕ} {y : ℝ}, wheelOutput M N x y →
    ∀ m : ℕ, 0 < m → ∃ k : ℕ, ∀ b : ℕ, 2 ≤ b → ∀ w : ℕ → ℚ,
      (allReading x m b w = allReading primes m b w +
        ((∑ i ∈ Finset.range k, (w (x i % m) - w (primes i % m)) / (b:ℚ)^(i+1) : ℚ) : ℝ)) ∧
      (Irrational (allReading x m b w) ↔ Irrational (allReading primes m b w))

/-- Apply the unconditional theorem on the original residue constants. -/
def residueTransferLaw : Prop :=
  ∀ {M N : ℕ} {x : ℕ → ℕ} {y : ℝ}, wheelOutput M N x y →
    ∀ m b : ℕ, 3 ≤ m → m < b →
      Irrational (∑' i : ℕ, ((x i % m : ℕ) : ℝ) / b^(i+1))

end RokickiConstant.GapModel
