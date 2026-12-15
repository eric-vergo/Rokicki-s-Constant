/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandVisibleTargets

/-! # Multiplicity decomposition for the signed fourth moment of one unit anchor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

abbrev Tensor := ℕ → ℕ → ℕ → ℕ → ℝ

def Symmetric (F : Tensor) :=
  (∀ x y z v, F x y z v = F y x z v) ∧
  (∀ x y z v, F x y z v = F x z y v) ∧
  (∀ x y z v, F x y z v = F x y v z)

noncomputable def total (J : Finset ℕ) (F : Tensor) :=
  ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, ∑ v ∈ J, F x y z v

noncomputable def oneOffset (J : Finset ℕ) (F : Tensor) := ∑ x ∈ J, F x x x x

noncomputable def twoOffsets (J : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ x ∈ J, ∑ y ∈ J, if x ≠ y then f x y else 0

noncomputable def threeOffsets (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, if x ≠ y ∧ z ≠ x ∧ z ≠ y then f x y z else 0

open scoped Classical in
noncomputable def fourOffsets (J : Finset ℕ) (F : Tensor) :=
  ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, ∑ v ∈ J,
    if x ≠ y ∧ z ≠ v ∧ separate x y z v then F x y z v else 0

def multiplicityLaw : Prop :=
  ∀ J : Finset ℕ, ∀ F : Tensor, Symmetric F →
    total J F = fourOffsets J F + 6 * threeOffsets J (fun x y z ↦ F x x y z) +
      4 * twoOffsets J (fun x y ↦ F x x x y) + 3 * twoOffsets J (fun x y ↦ F x x y y) +
      oneOffset J F

noncomputable def signedAnchor (y : ℕ) : Tensor := fun x t z v ↦
  turnRe x * turnRe t * turnRe z * turnRe v * jointMean y id ![x,t,z,v]

/-- The single-offset and two-offset terms have no spare logarithm of H.
The large multiplicities are accounted for separately from the signed cancellation. -/
def anchorMomentLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y H : ℕ, 2 ≤ y → 2 ≤ H →
    |total (Ioc 0 H) (signedAnchor y)| ≤ C *
      (H * (log y)^3 + (H:ℝ)^2 * (log y)^2 + (H:ℝ)^2 * (1 + log y) * (log H)^k)

end RokickiConstant.MarkedMoments.Lag.Band
