/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineTargets

/-! # Translates with one digit average across all admissible periodic templates -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

def sameWeight (P M D : ℕ) (u : ℤ) : Prop :=
  ∀ i : ℕ, ∀ j : ℤ,
    ∑ k ∈ range P, rootGridDigit (2^i*u+j*D) (M*D) k =
      ∑ k ∈ range P, rootGridDigit u (M*D) k

/-- A full block has the same sign average whenever there is no nearby mismatch. -/
def uniformBudgetLaw : Prop :=
  ∀ n P M D h B : ℕ, 0 < P → 0 < M → 0 < D → 0 < h → h ≤ P →
    0 < B → B ≤ 2^P → M*D ∣ 2^P-1 → ∀ u : ℤ, ¬ D ∣ u.natAbs → sameWeight P M D u →
    ∀ y : ℝ, (B:ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - u/((M:ℝ)*D)) →
    ∀ a : ℕ, a ≤ 1 → ∃ μ f, budget n P μ f ∧
      (P:ℝ)*μ = P-2*↑(∑ k ∈ range P, rootGridDigit u (M*D) k) ∧
      ∑ i ∈ Ico n (2*n), f i ≤ 12*(P:ℝ)*(count y n n h a + P + 1)

def uniformLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A → ∀ M D h B : ℕ,
      0 < M → 0 < D → 0 < h → h ≤ P → 0 < B → B ≤ 2^P → M*D ∣ 2^P-1 →
      ∀ u : ℤ, ¬ D ∣ u.natAbs → sameWeight P M D u →
      ∀ y : ℝ, (B:ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - u/((M:ℝ)*D)) →
      ∀ a : ℕ, a ≤ 1 → c*n ≤ (P:ℝ)^(2+ε) * count y n n h a

def orbitWeightLaw : Prop :=
  ∀ H M : ℕ, 2 ≤ H → 0 < M → M ∣ 2^H-1 →
    sameWeight (H*(2^H-1)) M (((2^H-1)^2)/M) 1

def negatingWeightLaw : Prop :=
  ∀ k M D : ℕ, 0 < k → 0 < M → 0 < D → M*D ∣ 2^k+1 →
    ∀ u : ℤ, ¬ D ∣ u.natAbs → sameWeight (2*k) M D u

def orbitSwitchLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ H p h : ℕ, 2 ≤ H → 0 < p → 0 < h →
      let λ₀ := 2^H-1
      let P := H*λ₀
      (P:ℝ) ≤ (log n)^A → p*(2^h-1) ∣ λ₀ → ∀ a : ℕ, a ≤ 1 →
        c*n ≤ (P:ℝ)^(2+ε) * count (p*(rokickiConstant - 1/(λ₀:ℝ)^2)) n n h a

def denseAt (y : ℝ) (h : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ 1 →
    c*n ≤ count y n n h a ∧ c*n ≤ count y 0 n h a

def concreteLaw : Prop :=
  denseAt (7*rokickiConstant - 1/7) 1 ∧ denseAt (3*rokickiConstant - 1/3) 1 ∧
  ∀ H h : ℕ, 2 ≤ H → 0 < h → h ∣ H →
    denseAt (rokickiConstant - 1/((2:ℝ)^H-1)^2) h

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
