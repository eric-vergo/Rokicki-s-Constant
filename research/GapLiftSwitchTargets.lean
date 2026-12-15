/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheelTargets
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Balanced switches preserving one full sum -/

open Filter Topology
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

/-- Full, unbounded entries. Parameter j reads the integer base j + 3. -/
noncomputable def higherSum (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑' i : ℕ, (x i : ℝ) / (j+3 : ℝ)^(i+1)

/-- All dependent cases below allow the field to depend on the binary target. -/
def independentIntervalLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ a b : ℝ, a < b ∧
    ∀ y ∈ Set.Icc a b, ∀ (K : Subfield ℝ) [Countable K], ∃ x : ℕ → ℕ,
      wheelOutput M N x y ∧ AlgebraicIndependent K (higherSum x)

def independentRationalLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ q : ℚ, primeSeries < q ∧ ¬dyadic (q-primeSeries) ∧
    ∀ (K : Subfield ℝ) [Countable K], ∃ x : ℕ → ℕ,
      wheelOutput M (N+1) x q ∧ (∀ i, x i ≡ primes i [MOD 4]) ∧
      reading x = Real.rokickiConstant ∧ AlgebraicIndependent K (higherSum x)

/-- Move a single switch arbitrarily far out. Every later coordinate moves
by a negligible amount relative to the selected one. -/
def hasScales {X : Type} [TopologicalSpace X] (F : X → ℕ → ℝ) : Prop :=
  Continuous F ∧ ∀ u : X, ∃ v : ℕ → X, Tendsto v atTop (𝓝 u) ∧
    (∀ n i, F (v n) i ≠ F u i) ∧ ∀ i j : ℕ, i < j →
      Tendsto (fun n ↦ (F (v n) j - F u j) / (F (v n) i - F u i)) atTop (𝓝 0)

def scalesLaw : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [BaireSpace X] (F : X → ℕ → ℝ), hasScales F →
    ∀ (K : Subfield ℝ) [Countable K], Dense {u | AlgebraicIndependent K (F u)}

end RokickiConstant.GapModel
