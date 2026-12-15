/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarTargets

/-! # A single horizontal edge limits precision throughout the strip -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- The period at precision L divides every horizontal displacement,
even those witnessed only at precision k in other ternary windows. -/
def mixedFarStripLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n L : ℕ, n ≤ C*k → k ≤ L →
    ∀ u v : ℕ × ℕ, u ≠ v → u.1 ≤ k → u.2 ≤ k → v.1 ≤ k → v.2 ≤ k →
      mixedEdge L n u v →
      ∃ P : ℕ, L < P^7 ∧ P ≤ 2^(4*k) ∧
        (∀ a b c d : ℕ × ℕ, mixedEdge k n a b → mixedEdge k n c d →
          (P:ℤ) ∣ ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)) ∧
        ∀ i j r : ℕ, mixedEdge k n (i,j) (i+r,j) → P ∣ r

/-- No nonparallelity hypothesis. The remote pair can be vertical,
horizontal or oblique, and need not touch the horizontal edge. -/
def mixedFarHorizontalLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n J : ℕ, n ≤ C*H → H ≤ J →
    let k := ⌊δ*H/16⌋₊
    ∀ u v : ℕ × ℕ, u ≠ v → heightEdge δ J k n u v →
      ∀ i j r : ℕ, 0 < r → heightEdge δ H k n (i,j) (i+r,j) →
        ⌊δ*J/16⌋₊ < r^7

end RokickiConstant.MixedPower
