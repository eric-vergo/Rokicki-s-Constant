/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSharedTargets

/-! # Distinct signed displacements across arbitrarily many ternary windows -/

open Filter Finset
namespace RokickiConstant.MixedPower

/-- The coordinates are signed offsets, translated by k for counting. -/
def observedDisplacement (k n : ℕ) (d : ℕ × ℕ) : Prop :=
  ∃ u v : ℕ × ℕ, mixedEdge k n u v ∧
    d.1 + v.1 = u.1 + k ∧ d.2 + v.2 = u.2 + k

/-- No anchored pair is assumed. The same period controls all displacements
in the binary strip, irrespective of the ternary bases witnessing them. -/
def mixedDisplacementLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ C*k →
    ∃ P : ℕ, k < P^7 ∧
      (∀ u v w t : ℕ × ℕ, mixedEdge k n u v → mixedEdge k n w t →
        (P:ℤ) ∣ ((u.1:ℤ)-v.1)*((w.2:ℤ)-t.2) - ((w.1:ℤ)-t.1)*((u.2:ℤ)-v.2)) ∧
      (∀ d e : ℕ × ℕ, observedDisplacement k n d → observedDisplacement k n e →
        d.2 = e.2 → d.1 ≡ e.1 [MOD P]) ∧
      ∀ F : Finset (ℕ × ℕ), (∀ d ∈ F, observedDisplacement k n d) →
        F.card ≤ (2*k+1)*(2*k/P+1)

/-- A pair with one displacement rules out a second displacement of
determinant one, even if the two ternary bases are arbitrarily far apart. -/
def mixedEdgeExclusionLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ C*k → ∀ r s t : ℕ,
    mixedEdge k n (s,0) (s+r,r+1) → ¬ mixedEdge k n (t,0) (t+r+1,r+2)

end RokickiConstant.MixedPower
