/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareMeasureTargets
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-! # Independent residues for ordinary sampling of even exponents -/

open MeasureTheory ProbabilityTheory Finset
namespace RokickiConstant.EvenSquares

/-- Coordinate zero records parity. Subsequent coordinates run over the odd primes. -/
noncomputable def base (i : ℕ) := Nat.nth Nat.Prime i

theorem base_prime (i : ℕ) : (base i).Prime := Nat.prime_nth_prime _

instance (i : ℕ) : NeZero (base i) := ⟨(base_prime i).ne_zero⟩

/-- A residue for each prime, including the prime two. -/
abbrev Stream := ∀ i : ℕ, ZMod (base i)

/-- Actual residue sequence of a positive integer, half the exponent. -/
noncomputable def residues (m : ℕ) : Stream := fun _ ↦ m

/-- Independent uniform coordinates over the prime residue rings. -/
noncomputable def coordinate (i : ℕ) : Measure (ZMod (base i)) := uniformOn Set.univ

instance (i : ℕ) : IsProbabilityMeasure (coordinate i) := by
  unfold coordinate
  infer_instance

noncomputable def streamLaw : Measure Stream := Measure.infinitePi coordinate

instance : IsProbabilityMeasure streamLaw := by
  unfold streamLaw
  infer_instance

theorem coord_zero (i : ℕ) :
    streamLaw {ω | ω i = 0} = (base i : ENNReal)⁻¹ := by
  have he : {ω : Stream | ω i = 0} = (fun ω ↦ ω i) ⁻¹' ({0} : Set (ZMod (base i))) := rfl
  rw [he, streamLaw, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
    Measure.infinitePi_map_eval, coordinate, uniformOn_univ, Measure.count_singleton,
    ZMod.card, one_div]

/-- The finite residue coordinates governing divisibility through the nth odd prime. -/
abbrev Initial (n : ℕ) := ∀ i : ↥(range (n + 1)), ZMod (base i)

/-- Forget all coordinates following the first n odd primes. -/
def initial (n : ℕ) (ω : Stream) : Initial n := (range (n + 1)).restrict ω

theorem initial_measurable (n : ℕ) : Measurable (initial n) :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply i.val

theorem initial_card (n : ℕ) : Fintype.card (Initial n) = modulus n := by
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Finset.prod_coe_sort, Finset.prod_range_succ', mul_comm]
  simp [base, oddPrime, modulus]

theorem initial_singleton (n : ℕ) (a : Initial n) :
    streamLaw {ω | initial n ω = a} = (modulus n : ENNReal)⁻¹ := by
  have he : {ω | initial n ω = a} = (initial n) ⁻¹' {a} := rfl
  rw [he, ← Measure.map_apply (initial_measurable n) (measurableSet_singleton _)]
  unfold streamLaw initial
  rw [Measure.infinitePi_map_restrict, Measure.pi_singleton]
  simp only [coordinate, uniformOn_univ, Measure.count_singleton, ZMod.card, one_div]
  rw [← ENNReal.prod_inv_distrib (f := fun i : ↥(range (n + 1)) ↦ (base i : ENNReal))
    (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))]
  rw [← initial_card n, Fintype.card_pi]
  simp [ZMod.card]

end RokickiConstant.EvenSquares
