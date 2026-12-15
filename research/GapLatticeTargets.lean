/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxRational
import research.GapBoxVolume

/-! # A changing carry lattice for ordered distinct bases -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Box.Lattice

/-- The smaller base is g·u and the larger base is g·v. -/
structure Bases (b c : ℕ) where
  lo : 2 ≤ b
  lt : b < c
  g : ℕ
  u : ℕ
  v : ℕ
  left : b = g*u
  right : c = g*v
  cop : u.Coprime v

namespace Bases
variable {b c : ℕ} (P : Bases b c)

/-- Allowed actual block lengths, including 1 for retries. -/
def valid (L : ℕ) := ∃ t : ℕ, L = t*P.g.factorial + 1

def pitch (L : ℕ) := (P.v-P.u)*P.g^L

def period (h L : ℕ) := b^L * P.v^L * P.g^h

end Bases

def peelLaw : Prop :=
  ∀ {b c : ℕ} (P : Bases b c) (h L : ℕ), P.valid L →
    ∀ x y : ℤ, (P.pitch L:ℤ) ∣ y-x →
      ∃ (r : Fin (P.period h L)) (s t : ℤ),
        x = r.val + (b:ℤ)^L*s ∧ y = r.val + (c:ℤ)^L*t ∧
        (P.pitch h:ℤ) ∣ t-s

/-- The entire rectangle, one sequence per pair, at the product rate. -/
def distinctLaw : Prop :=
  ∀ b c M N : ℕ, 2 ≤ b → b < c → 0 < M →
    ∃ l r s t : ℝ, l < r ∧ s < t ∧
      ∀ y ∈ Set.Icc l r, ∀ z ∈ Set.Icc s t, ∃ x : ℕ → ℕ,
        output (b*c) M N x ∧ HasSum (entry b x) y ∧ HasSum (entry c x) z

def distinctRationalLaw : Prop :=
  ∀ b c M N : ℕ, 2 ≤ b → b < c → 0 < M →
    ∃ (q r : ℚ) (x : ℕ → ℕ), output (b*c) M N x ∧
      HasSum (entry b x) q ∧ HasSum (entry c x) r ∧
      (∑' i, entry b primes i) < q ∧ (∑' i, entry c primes i) < r ∧
      offGrid b q ∧ offGrid c r ∧
      (∃ᶠ i in Filter.atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) ∧
      containsReadings (sourceField ∅) x

end Box.Lattice

end RokickiConstant.GapModel
