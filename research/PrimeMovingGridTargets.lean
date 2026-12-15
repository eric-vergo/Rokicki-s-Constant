/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PowerGridTargets

/-! # Near multiples with a moving odd coefficient of small doubling order -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

/-- The tolerance exponent for the multiplier and the residual. -/
noncomputable def margin (ε : ℝ) : ℝ := min (1/16) (ε/32)

def movingLaw : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/6 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ J : ℕ in atTop, ∀ A P b D : ℕ, 0 < A → 0 < P → 2^P ≡ 1 [MOD A] →
      (P:ℝ) ≤ (J:ℝ)^α → 0 < b → 0 < D → (b:ℝ) ≤ D * (2:ℝ)^(margin ε*J) →
      |(b:ℝ)*D - A*2^J| ≤ (2:ℝ)^(margin ε*J) →
      ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 →
        b*D ≠ A*2^J ∧ a ≠ 0 ∧ (2:ℝ)^((a.natAbs*D).factorization 2) < (D:ℝ)^ε

/-- A fixed coefficient three already reaches denominators separated from
every near-power multiple with b ≤ D^(1+1/16), at every exponent k. -/
def tripleLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
    let D : ℕ := 3*2^J-1
    (∀ b k : ℕ, 0 < b → (b:ℝ) ≤ (D:ℝ)^((1:ℝ)+1/16) →
      (2:ℝ)^((k:ℝ)/16) < |(b:ℝ)*D - 2^k|) ∧
    (∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD D] → 3*J ≤ P) ∧
    ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 →
      a ≠ 0 ∧ (2:ℝ)^((a.natAbs*D).factorization 2) < (D:ℝ)^ε

end RokickiConstant.MarkedMoments.Lag.MovingGrid
