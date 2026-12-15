/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedClusterTargets

/-! # Target for a common denominator across disjoint ternary windows -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- The two points share a ternary base, but a second pair may use any other base. -/
def mixedEdge (k n : ℕ) (u v : ℕ × ℕ) : Prop :=
  ∃ m : ℕ, mixedCell k n m u.1 u.2 ∧ mixedCell k n m v.1 v.2

/-- One anchored nonvertical pair at fixed binary depth supplies the denominator.
Ternary variation within any edge forces 3 to be a unit. -/
def mixedSharedLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n a b d : ℕ, n ≤ C*k → 0 < a →
    mixedEdge k n (0,d) (a,b) →
    ∃ (q P : ℕ) (z : ℤ), 1 < q ∧ q ≤ 2^(3*k) ∧ q.Coprime z.natAbs ∧
      |q*(2:ℝ)^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k) ∧
      q.Coprime 2 ∧ k < P^7 ∧ P = orderOf (2 : ZMod q) ∧
      ∀ u v : ℕ × ℕ, mixedEdge k n u v →
        2^u.1 * 3^v.2 ≡ 2^v.1 * 3^u.2 [MOD q] ∧ (u.2 ≠ v.2 → q.Coprime 3) ∧
        ∀ w t : ℕ × ℕ, mixedEdge k n w t →
          (P:ℤ) ∣ ((u.1:ℤ)-v.1)*((w.2:ℤ)-t.2) - ((w.1:ℤ)-t.1)*((u.2:ℤ)-v.2)

end RokickiConstant.MixedPower
