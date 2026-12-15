/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedJointTargets

/-! # Simultaneous restrictions on mixed binary and ternary returns -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

/-- The two coordinate minima need not be attained at the same point. -/
def mixedCell (k n m i j : ℕ) : Prop :=
  i ≤ k ∧ j ≤ k ∧ shiftHit (n+i) (m+j) (1 / (2:ℝ)^(8*k))

/-- If at least two binary indices occur, all hits in this square obey
a single congruence. The prime 3 is a unit whenever a positive ternary
offset occurs. For a horizontal line no ternary cancellation is needed. -/
def mixedDivisorLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n m d a b r : ℕ, n ≤ C*k →
    mixedCell k n m 0 d → mixedCell k n m r 0 → 0 < a → mixedCell k n m a b →
    ∃ q : ℕ, 0 < q ∧ q.Coprime 2 ∧
      (∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] → k < P^7) ∧
      ∀ i j : ℕ, mixedCell k n m i j →
        q.Coprime (3^j) ∧ 2^i * 3^d ≡ 3^j [MOD q]

/-- The congruence of the two sums means that P divides the signed
double area. It allows collinear triples, including repeated points. -/
def mixedPattern (k : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∃ P : ℕ, k < P^7 ∧
    (∀ u ∈ F, ∀ v ∈ F, u.2 = v.2 → u.1 ≡ v.1 [MOD P]) ∧
    (∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F,
      u.1*v.2 + v.1*w.2 + w.1*u.2 ≡ u.1*w.2 + v.1*u.2 + w.1*v.2 [MOD P]) ∧
    F.card ≤ (k+1) * (k / P + 1)

/-- The exponent box may sit anywhere on the ternary axis. -/
def mixedClusterLaw : Prop :=
  ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n m : ℕ, n ≤ C*k →
    ∀ F : Finset (ℕ × ℕ), (∀ w ∈ F, mixedCell k n m w.1 w.2) → mixedPattern k F

/-- Full-height version at the original return cutoff. -/
def mixedBoxLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop, ∀ n m : ℕ, H = max n m →
    let k := ⌊δ*H/16⌋₊
    ∀ F : Finset (ℕ × ℕ), (∀ w ∈ F, w.1 ≤ k ∧ w.2 ≤ k ∧
      shiftHit (n+w.1) (m+w.2) (1 / |(2:ℝ)^(n+w.1)-3^(m+w.2)|^δ)) →
      mixedPattern k F

end RokickiConstant.MixedPower
