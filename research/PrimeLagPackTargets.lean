/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets

/-! # A short odd relation and simultaneous quantiles for equal prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

/-- Displacements obtained by exactly k signed steps. -/
inductive Walk (S : Finset ℕ) : ℕ → ℤ → Prop
  | zero : Walk S 0 0
  | add {k : ℕ} {x : ℤ} {d : ℕ} : Walk S k x → d ∈ S → Walk S (k+1) (x+d)
  | sub {k : ℕ} {x : ℤ} {d : ℕ} : Walk S k x → d ∈ S → Walk S (k+1) (x-d)

/-- Nonzero g is the common gcd, with every step an odd multiple.
Zero g means no positive common odd-multiple representation. -/
def core (S : Finset ℕ) (g : ℕ) : Prop :=
  (∀ a : ℕ, (∀ d ∈ S, a ∣ d) → a ∣ g) ∧
    (0 < g → ∀ d ∈ S, ∃ j : ℕ, d = (2*j+1)*g) ∧
    (g = 0 → ¬∃ q : ℕ, 0 < q ∧ ∀ d ∈ S, ∃ j : ℕ, d = (2*j+1)*q)

def oddWalkLaw : Prop :=
  ∀ D : ℕ, ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc 1 D →
    ∃ g k : ℕ, core S g ∧ g ≤ D ∧ Walk S (2*k+1) g ∧
      (2*k+1)*S.card*max 1 g ≤ 16*D

def chargeLaw : Prop :=
  ∀ n D M : ℕ, ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc 1 D →
    (∀ d ∈ S, lagMatches n d + 2*d ≤ M) →
    ∃ g : ℕ, core S g ∧ g ≤ D ∧ S.card*max 1 g*lagMatches n g ≤ 16*D*M

/-- All lags in one set share a single witness for both digits. -/
def coreLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, (D:ℝ) ≤ (log n)^A → ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc 1 D →
      ∃ g : ℕ, core S g ∧ g ≤ D ∧ ∃ d ∈ S, ∀ a : ℕ, a ≤ 1 →
        c * S.card * n ≤ (D:ℝ) * ((max 1 g : ℕ):ℝ)^ε * lagCount n d a

def quantileLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, (D:ℝ) ≤ (log n)^A → ∀ S : Finset ℕ, S.Nonempty → S ⊆ Icc 1 D →
      ∃ d ∈ S, ∀ a : ℕ, a ≤ 1 →
        c * ((S.card:ℝ)/D)^(1+ε) * n ≤ lagCount n d a

def fewBadLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, ((2*D:ℕ):ℝ) ≤ (log n)^A → ∀ K : ℝ, 0 ≤ K →
      (#((Icc D (2*D)).filter fun d : ℕ ↦ 0 < d ∧ ∃ a : ℕ, a ≤ 1 ∧
        (d:ℝ) * lagCount n d a ≤ K*n) : ℝ) ≤ C*K*(D:ℝ)^ε

end RokickiConstant.MarkedMoments.Lag.Packing
