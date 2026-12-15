/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarStripTargets

/-! # One period at the actual precision of the remote pair -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Only u,v need height at least J. At height H the same period divides
all determinants and all horizontal differences, independently of m. -/
def mixedFarPeriodLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n J : ℕ, n ≤ C*H → H ≤ J →
    let k := ⌊δ*H/16⌋₊
    let E := heightEdge δ H k n
    ∀ u v : ℕ × ℕ, u ≠ v → heightEdge δ J k n u v →
      ∃ P : ℕ, ⌊δ*J/16⌋₊ < P^7 ∧ P ≤ 2^(4*k) ∧
        (∀ a b c d : ℕ × ℕ, E a b → E c d →
          (P:ℤ) ∣ ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)) ∧
        ∀ i j r : ℕ, E (i,j) (i+r,j) → P ∣ r

end RokickiConstant.MixedPower
