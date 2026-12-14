/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-! # Finite inversion of signed counts by binomial moments -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- Normalized Taylor coefficient of the polynomial with coefficients a,
evaluated at x. Only the coefficients below B enter the sample. -/
noncomputable def moment (B : ℕ) (a : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ range B, a d * d.choose k * x ^ (d - k)

/-- Exact inversion at the unmarked endpoint, and a remainder bound
for translating any coefficient over a shorter step. -/
def finiteInversion : Prop :=
  ∀ (B : ℕ) (a : ℕ → ℝ), 0 < B →
    a 0 = ∑ k ∈ range B, (-1 : ℝ) ^ k * moment B a 1 k ∧
    ∀ (x h : ℝ), 0 ≤ h → h ≤ x → x ≤ 1 → ∀ k r : ℕ,
      |moment B a (x - h) k -
        ∑ i ∈ range r, (-h) ^ i * (k + i).choose k * moment B a x (k + i)| ≤
        h ^ r * (k + r).choose k * moment B (fun d ↦ |a d|) 1 (k + r)

/-- Fixed-order signed cancellation and geometric bounds on the absolute
binomial moments recover the coefficient with no extra positions. -/
def geometricInversion : Prop :=
  ∀ (B : ℕ → ℕ) (a : ℕ → ℕ → ℝ), (∀ N, 0 < B N) →
    (∀ k, Tendsto (fun N ↦ moment (B N) (a N) 1 k) atTop (𝓝 0)) →
    (∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ k, ∀ᶠ N in atTop,
      moment (B N) (fun d ↦ |a N d|) 1 k ≤ C * A ^ k) →
    Tendsto (fun N ↦ a N 0) atTop (𝓝 0)

end RokickiConstant.MarkedMoments
