/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedDisplacementTargets

/-! # Signed displacement constraints at the true return tolerance -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

/-- Each vertex uses its own nonzero multiplier. The two vertices of an edge
lie in one ternary window, and different edges may use unrelated windows. -/
def heightEdge (δ : ℝ) (H k n : ℕ) (u v : ℕ × ℕ) : Prop :=
  ∃ m : ℕ, ∀ w ∈ ({u,v} : Finset (ℕ × ℕ)), w.1 ≤ k ∧ w.2 ≤ k ∧
    H ≤ max (n+w.1) (m+w.2) ∧
    shiftHit (n+w.1) (m+w.2) (1 / |(2:ℝ)^(n+w.1)-3^(m+w.2)|^δ)

/-- One simultaneous bound for all ternary windows, counting vectors
rather than occurrences. The forbidden pair can span disjoint windows. -/
def mixedSharedReturnLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, n ≤ C*H →
    let k := ⌊δ*H/16⌋₊
    let E := heightEdge δ H k n
    ∃ P : ℕ, k < P^7 ∧
      (∀ u v w t : ℕ × ℕ, E u v → E w t →
        (P:ℤ) ∣ ((u.1:ℤ)-v.1)*((w.2:ℤ)-t.2) - ((w.1:ℤ)-t.1)*((u.2:ℤ)-v.2)) ∧
      (∀ F : Finset (ℕ × ℕ),
        (∀ d ∈ F, ∃ u v : ℕ × ℕ, E u v ∧ d.1+v.1 = u.1+k ∧ d.2+v.2 = u.2+k) →
        F.card ≤ (2*k+1)*(2*k/P+1)) ∧
      ∀ r s t : ℕ, E (s,0) (s+r,r+1) → ¬ E (t,0) (t+r+1,r+2)

end RokickiConstant.MixedPower
