/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTurn

/-! # Signed sums subject to squarefree pairwise congruences -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- A row condition is either impossible or a single squarefree progression. -/
def Progression (A : ℕ → Prop) :=
  (∀ x, ¬ A x) ∨ ∃ q a : ℕ, Squarefree q ∧ ∀ x, A x ↔ x ≡ a [MOD q]

open scoped Classical in
noncomputable def row (H u v : ℕ) (A : ℕ → Prop) :=
  ∑ x ∈ Ioc 0 H, if x ≠ u ∧ x ≠ v ∧ A x then turnRe x else 0

def rowLaw : Prop :=
  ∀ H u v, ∀ A : ℕ → Prop, Progression A → |row H u v A| ≤ 8

/-- Compatibility with one distinguished pair and four cross-congruences. -/
def links (S T U V : ℕ) (x y u v : ℕ) :=
  x ≡ u [MOD S] ∧ x ≡ v [MOD T] ∧ y ≡ u [MOD U] ∧ y ≡ v [MOD V]

def separate (x y u v : ℕ) := x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v

open scoped Classical in
noncomputable def fourGrid (H : ℕ) (A B C D : ℕ → Prop) (Q R S T U V : ℕ) :=
  let J := Ioc 0 H
  ∑ a ∈ J ×ˢ J, ∑ b ∈ J ×ˢ J,
    if a.1 ≠ a.2 ∧ b.1 ≠ b.2 ∧ separate a.1 a.2 b.1 b.2 ∧
      A a.1 ∧ B a.2 ∧ C b.1 ∧ D b.2 ∧ a.1 ≡ a.2 [MOD Q] ∧
      b.1 ≡ b.2 [MOD R] ∧ links S T U V a.1 a.2 b.1 b.2 then
      turnRe a.1 * turnRe a.2 * turnRe b.1 * turnRe b.2 else 0

/-- Uniform in six squarefree moduli, including shared prime factors. -/
def fourGridLaw : Prop :=
  ∀ H, ∀ A B C D : ℕ → Prop,
    Progression A → Progression B → Progression C → Progression D →
    ∀ Q R S T U V, Squarefree Q → Squarefree R → Squarefree S →
    Squarefree T → Squarefree U → Squarefree V →
    |fourGrid H A B C D Q R S T U V| ≤ 136 * (H:ℝ)^2

end RokickiConstant.MarkedMoments.Lag.Band
