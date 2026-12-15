/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorTargets
import research.PrimeLagBandLabelTargets

/-! # Signed event sums for arbitrary positive vertex multiplicities -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- One constraint for every ordered-by-index pair. -/
abbrev Edge (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

noncomputable def assignments (m H : ℕ) :=
  Fintype.piFinset (fun _ : Fin m ↦ Ioc 0 H)

noncomputable def signedTerm {m : ℕ} (t : Fin m → ℕ) (x : Fin m → ℕ) :=
  ∏ i, (turnRe (x i))^(t i)

noncomputable def separatedMoment {m : ℕ} (H : ℕ) (A : Fin m → ℕ → Prop)
    (t : Fin m → ℕ) (q : Edge m → ℕ) (S : Finset (Edge m)) :=
  ∑ x ∈ assignments m H,
    if (∀ i, A i (x i)) ∧ (∀ e : Edge m, x e.val.1 ≡ x e.val.2 [MOD q e]) ∧
        (∀ e ∈ S, x e.val.1 ≠ x e.val.2)
    then signedTerm t x else 0

def separatedLaw : Prop :=
  ∀ m r H : ℕ, 0 < H → ∀ t : Fin m → ℕ, (∀ i, 0 < t i) → (∑ i, t i) = 2*r →
    ∀ A : Fin m → ℕ → Prop, (∀ i, Progression (A i)) →
    ∀ q : Edge m → ℕ, (∀ e, Squarefree (q e)) → ∀ S : Finset (Edge m),
      |separatedMoment H A t q S| ≤ 2^S.card * (6*(H:ℝ))^r

def signedEventLaw : Prop :=
  ∀ m r H : ℕ, 0 < H → ∀ t : Fin m → ℕ, (∀ i, 0 < t i) → (∑ i, t i) = 2*r →
    ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → ∀ e : ℕ → Label m,
      |∑ x ∈ assignments m H, (if Function.Injective x then signedTerm t x else 0) *
        event B e x| ≤ 2^(Fintype.card (Edge m)) * (6*(H:ℝ))^r

end RokickiConstant.MarkedMoments.Lag.Band
