/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSharedReturnTargets

/-! # A precision ceiling for one remote edge in a binary strip -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Only the edge u,v needs the finer precision. Its offsets stay in the
small box. The common doubling period must grow with the finer scale. -/
def mixedFarLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n L : ℕ, n ≤ C*k → k ≤ L →
    ∀ u v : ℕ × ℕ, u ≠ v → u.1 ≤ k → u.2 ≤ k → v.1 ≤ k → v.2 ≤ k →
      mixedEdge L n u v →
      ∃ P : ℕ, L < P^7 ∧ P ≤ 2^(4*k) ∧
        ∀ a b c d : ℕ × ℕ, mixedEdge k n a b → mixedEdge k n c d →
          (P:ℤ) ∣ ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)

/-- A nonzero determinant among any two edges constrains even an unrelated
pair of distinct hits at height at least J within the same binary strip. -/
def mixedFarReturnLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n J : ℕ, n ≤ C*H → H ≤ J →
    let k := ⌊δ*H/16⌋₊
    let L := ⌊δ*J/16⌋₊
    ∀ u v : ℕ × ℕ, u ≠ v → heightEdge δ J k n u v →
      L < 2^(28*k) ∧
      ∀ a b c d : ℕ × ℕ, heightEdge δ H k n a b → heightEdge δ H k n c d →
        let Δ := ((a.1:ℤ)-b.1)*((c.2:ℤ)-d.2) - ((c.1:ℤ)-d.1)*((a.2:ℤ)-b.2)
        Δ ≠ 0 → L < Δ.natAbs^7

end RokickiConstant.MixedPower
