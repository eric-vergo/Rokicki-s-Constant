/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedPowerTargets
import Mathlib.Data.Fintype.Card

/-! # Uniform sparsity of finite-prime weighted rational approximations -/

open Real Finset
namespace RokickiConstant.MixedPower

/-- The part supported on the chosen primes. Only positive inputs are used. -/
def smoothPart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, ordProj[p] n

/-- The residual equals q² |(U/T)x − u/q| for D = Uq and a = Tu,
where U and T are the smooth parts. -/
noncomputable def smoothResidual (S : Finset ℕ) (x : ℝ) (a D : ℕ) : ℝ :=
  |D*x - a| * D / ((smoothPart S a : ℝ) * smoothPart S D)

def primitivePair (a D : ℕ) : Prop := 0 < a ∧ a ≤ D ∧ a.Coprime D

/-- The signed bin for each prime has 2M+1 possibilities, including zero. -/
def smoothPackingLaw : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (x B : ℝ), 1 < B → ∀ (M : ℕ)
    (F : Finset (ℕ × ℕ)), (∀ w ∈ F, primitivePair w.1 w.2 ∧
      B^M ≤ w.2 ∧ (w.2:ℝ) < B^(M+1) ∧
      smoothResidual S x w.1 w.2 ≤ 1 / (2*B^(S.card+1))) →
    F.card ≤ (2*M+1)^S.card

/-- Uniform in the real number, with no algebraicity assumption. -/
def smoothCountLaw : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ (x X : ℝ), 3 ≤ X → ∀ F : Finset (ℕ × ℕ),
      (∀ w ∈ F, primitivePair w.1 w.2 ∧ (w.2:ℝ) ≤ X ∧
        smoothResidual S x w.1 w.2 ≤ 1/(w.2:ℝ)^η) →
      (F.card:ℝ) ≤ C * log (log X)

end RokickiConstant.MixedPower
