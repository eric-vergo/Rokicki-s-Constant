/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Rule30Equivalents.Christol
import RokickiConstant.General.Automatic
import research.external.PrimeDigitInputs

/-! # Prime-digit power series over finite fields -/

open Finset Filter Topology
open scoped RatFunc LaurentSeries

namespace RokickiConstant.External

open Rule30Equivalents

/-- Algebraicity of a binary series over a prime field forces its aligned blocks to be
determined by finitely many prefix states. Each state records all kernel subsequences
evaluated at the prefix index. -/
private theorem blockTransport_of_isAlgebraic {p : ℕ} [Fact p.Prime] (a : ℕ → ℕ)
    (ha : ∀ n, a n ≤ 1)
    (h : IsAlgebraic (RatFunc (ZMod p))
      ((PowerSeries.mk fun n ↦ (a n : ZMod p)) : (ZMod p)⸨X⸩)) :
    HasBlockTransport p a := by
  classical
  let bit (n : ℕ) : Bool := decide (a n = 1)
  have hser : LinearRelations.series (ZMod p) bit = PowerSeries.mk (fun n ↦ (a n : ZMod p)) := by
    ext n
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ha n) with hn | hn <;>
      simp [LinearRelations.toK, bit, hn]
  have hf := (Christol.isAutomatic_iff_isAlgebraic (p := p) bit).mpr (hser ▸ h)
  let K := ↥(Automatic.kernel p bit)
  let : Finite K := hf.to_subtype
  let state (n : ℕ) (g : K) : Bool := g.val n
  refine ⟨K → Bool, inferInstance, state, ?_⟩
  intro m j j' _ _ he r hr
  let g : K := ⟨fun n ↦ bit (p ^ m * n + r), m, r, hr, rfl⟩
  have eqBit := congrFun he g
  change decide (a (p ^ m * j + r) = 1) = decide (a (p ^ m * j' + r) = 1) at eqBit
  have heq := decide_eq_decide.mp eqBit
  rw [Nat.mul_comm j, Nat.mul_comm j']
  have := ha (p ^ m * j + r)
  have := ha (p ^ m * j' + r)
  omega

/-- A binary series with positive mean and zero runs of every length is transcendental
over each rational function field 𝔽ₚ(X). -/
theorem transcendental_series_of_zero_runs_of_mean (p : ℕ) [hp : Fact p.Prime] (a : ℕ → ℕ)
    (ha : ∀ n, a n ≤ 1) (hrun : ∀ L, ∃ s, ∀ i < L, a (s + i) = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, (a k : ℝ)) / N) atTop (𝓝 δ)) :
    Transcendental (RatFunc (ZMod p))
      ((PowerSeries.mk fun n ↦ (a n : ZMod p)) : (ZMod p)⸨X⸩) := by
  intro halg
  exact not_hasBlockTransport hrun (fun _ hj ↦
    eventually_exists_ne_zero_of_tendsto_mean hδ hmean hp.out.two_le hj)
    (blockTransport_of_isAlgebraic a ha halg)

/-- The reduction of the original generating function modulo every prime is transcendental over
the rational function field. The zero constant coefficient is included. -/
theorem transcendental_rokickiSeries_mod_prime (p : ℕ) [Fact p.Prime] :
    Transcendental (RatFunc (ZMod p))
      ((PowerSeries.mk fun n ↦ (rokickiCoeff n : ZMod p)) : (ZMod p)⸨X⸩) := by
  refine transcendental_series_of_zero_runs_of_mean p _ ?_
    (shiuHypothesis (by norm_num)).exists_forall_lt_rokickiCoeff_eq_zero (by norm_num)
    (tendsto_rokickiCoeff_mean PNT.tendsto_rokickiDigit_mean)
  rintro (_ | n)
  · decide
  · exact Real.rokickiDigit_le_one n

end RokickiConstant.External

#print axioms Rule30Equivalents.Christol.isAutomatic_iff_isAlgebraic
#print axioms RokickiConstant.External.transcendental_series_of_zero_runs_of_mean
#print axioms RokickiConstant.External.transcendental_rokickiSeries_mod_prime
