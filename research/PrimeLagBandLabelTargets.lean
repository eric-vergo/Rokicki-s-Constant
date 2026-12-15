/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCRT
import research.PrimeLagBandSignTargets

/-! # Signed cancellation for the local collision indicators -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

noncomputable def event {m : ℕ} (B : Finset ℕ) (e : ℕ → Label m) (a : Fin m → ℕ) :=
  ∏ p ∈ B, hit p a (e p)

open scoped Classical in
noncomputable def eventFour (H : ℕ) (B : Finset ℕ) (e : ℕ → Label 4) :=
  let J := Ioc 0 H
  ∑ a ∈ J ×ˢ J, ∑ b ∈ J ×ˢ J, if a.1 ≠ a.2 ∧ b.1 ≠ b.2 ∧ separate a.1 a.2 b.1 b.2 then
    turnRe a.1 * turnRe a.2 * turnRe b.1 * turnRe b.2 * event B e ![a.1,a.2,b.1,b.2] else 0

open scoped Classical in
noncomputable def eventThree (H : ℕ) (B : Finset ℕ) (e : ℕ → Label 3) :=
  let J := Ioc 0 H
  ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, if x ≠ y ∧ z ≠ x ∧ z ≠ y then
    turnRe x ^ 2 * turnRe y * turnRe z * event B e ![x,y,z] else 0

/-- The same positive count bound holds regardless of how many primes or collisions occur. -/
def eventLaw : Prop :=
  ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → ∀ H : ℕ,
    (∀ e : ℕ → Label 4, |eventFour H B e| ≤ 136 * (H:ℝ)^2) ∧
    (∀ e : ℕ → Label 3, |eventThree H B e| ≤ 8 * (H:ℝ)^2)

end RokickiConstant.MarkedMoments.Lag.Band
