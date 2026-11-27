/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import RokickiConstant.General.NaturalBoundary
import Rule30Equivalents.Szego

/-!
# Szegő's theorem from an external proof, and the natural boundary

This file connects `RokickiConstant.SzegoStatement` to the published Lean proof of Szegő's theorem
for `0/1` sequences, `Rule30Equivalents.Szego.eventuallyPeriodic_of_continuation`, from the
Wolfram Institute's Rule 30 Prize Kit (repository `WolframInstitute/Rule30PrizeKit`, commit
`fe21c6e1d73fe7cc27072bdd764d0242c99fb727`, modules `Rule30Equivalents.*` and
`Ruliology.CellularAutomata.*`). The external code is not part of this repository and this file
is not part of the build.

## Checking this file

Run `lake build` and then `python3 -B research/external/check-szego.py` from the research
checkout. The script verifies the source digests, compiles the unmodified upstream modules
in the ignored build directory and prints the axiom dependencies of the closed theorem.
-/

open Filter Topology Metric

namespace RokickiConstant

/-! ### The ball form of Szegő's theorem -/

/-- Szegő's theorem for `0/1` coefficients, with continuation given on a ball. -/
def BallSzegoStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ k, d k ≤ 1) → ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r → ∀ g : ℂ → ℂ,
    AnalyticOnNhd ℂ g (ball ζ r) → (∀ z ∈ ball ζ r, ‖z‖ < 1 → g z = binarySeries d z) →
      ∃ T P : ℕ, 0 < P ∧ ∀ t, T ≤ t → d (t + P) = d t

/-- A continuation at a point gives a ball on which the continuation is analytic and agrees
with the series inside the disk. -/
theorem HasAnalyticContinuationAt.exists_ball {F : ℂ → ℂ} {ζ : ℂ}
    (h : HasAnalyticContinuationAt F ζ) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball ζ r) ∧
      ∀ z ∈ ball ζ r, ‖z‖ < 1 → g z = F z := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually_analyticAt.and he)
  exact ⟨r, hr, g, fun z hz ↦ (hball z hz).1, fun z hz ↦ (hball z hz).2⟩

theorem szegoStatement_of_ball (h : BallSzegoStatement) : SzegoStatement := by
  intro d hd ζ hζ hc
  obtain ⟨r, hr, g, hg, he⟩ := hc.exists_ball
  obtain ⟨T, P, hP, hper⟩ := h d hd ζ hζ r hr g hg he
  exact ⟨P, hP, eventually_atTop.mpr ⟨T, hper⟩⟩

/-! ### The external theorem -/

/-- The external coefficients of the Boolean sequence `d k = 1` are the digits `d k`. -/
theorem rule30_coef_eq {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (k : ℕ) :
    Rule30Equivalents.NaturalBoundary.coef (fun k ↦ decide (d k = 1)) k = (d k : ℂ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd k) with h | h <;>
    simp [Rule30Equivalents.NaturalBoundary.coef, h]

/-- The external generating function of the Boolean sequence `d k = 1` is `binarySeries d`. -/
theorem rule30_genFun_eq {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (z : ℂ) :
    Rule30Equivalents.NaturalBoundary.genFun (fun k ↦ decide (d k = 1)) z = binarySeries d z := by
  simp only [Rule30Equivalents.NaturalBoundary.genFun, binarySeries, rule30_coef_eq hd]

/-- **Szegő's theorem**, ball form, from
`Rule30Equivalents.Szego.eventuallyPeriodic_of_continuation`. -/
theorem ballSzegoStatement_rule30 : BallSzegoStatement := by
  intro d hd ζ hζ r hr g hg he
  obtain ⟨T, P, hP, hper⟩ := Rule30Equivalents.Szego.eventuallyPeriodic_of_continuation hζ hr hg
    fun z hz hz₁ ↦ (he z hz hz₁).trans (rule30_genFun_eq hd z).symm
  refine ⟨T, P, hP, fun t ht ↦ ?_⟩
  have h : (d (t + P) : ℂ) = d t := by
    rw [← rule30_coef_eq hd, ← rule30_coef_eq hd, Rule30Equivalents.NaturalBoundary.coef,
      Rule30Equivalents.NaturalBoundary.coef,
      show decide (d (t + P) = 1) = decide (d t = 1) from hper t ht]
  exact_mod_cast h

/-- **Szegő's theorem** for `0/1` coefficients. -/
theorem szegoStatement_rule30 : SzegoStatement :=
  szegoStatement_of_ball ballSzegoStatement_rule30

/-- **Natural boundary.** The unit circle is the natural boundary of the digit series. -/
theorem hasNaturalBoundary_digitSeries_rule30 : HasNaturalBoundary digitSeries :=
  hasNaturalBoundary_digitSeries_of_szego szegoStatement_rule30

end RokickiConstant

#print axioms RokickiConstant.hasNaturalBoundary_digitSeries_rule30
