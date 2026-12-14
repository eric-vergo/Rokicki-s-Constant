/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareSparse
import research.external.EvenSquareMeasurable
import research.SparseSample
import Mathlib.Topology.Instances.ZMod

/-! # A measurable carrier of sparse prime subsequences -/

open MeasureTheory Filter Topology Finset
namespace RokickiConstant.EvenSquares

private theorem bounded_closed (K : ℕ) : IsClosed (boundedCharge K) := by
  have hc (i : ℕ) : Continuous (charge i) := by
    let f (x : ZMod (base (i + 1))) : ℝ := if x = 0 then (Real.sqrt (i + 1))⁻¹ else 0
    exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply (i + 1))
  unfold boundedCharge
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_le (continuous_finsetSum _ fun i _ ↦ hc i)
    continuous_const

theorem continuousAt_readStream {ω : Stream} (h : (Set.ofPred (keep ω)).Infinite) :
    ContinuousAt readStream ω := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (readStream_close h hε).exists
  have hc : Continuous (initial n) := continuous_pi fun i ↦ continuous_apply i.val
  have he : ∀ᶠ τ in 𝓝 ω, initial n τ = initial n ω :=
    hc.continuousAt.eventually (isOpen_discrete {initial n ω} |>.mem_nhds (Set.mem_singleton _))
  exact he.mono fun τ hτ ↦ hn τ hτ.symm

theorem compact_image (K : ℕ) : IsCompact (readStream '' boundedCharge K) :=
  (bounded_closed K).isCompact.image_of_continuousOn fun _ h ↦
    (continuousAt_readStream (bounded_infinite h)).continuousWithinAt

/-- The union over integer bounds on the weighted divisor sum. -/
def carrier : Set ℝ := ⋃ K : ℕ, readStream '' boundedCharge K

theorem carrier_measurable : MeasurableSet carrier :=
  MeasurableSet.iUnion fun K ↦ (compact_image K).measurableSet

theorem carrier_full : ∀ᵐ x ∂biasMeasure, x ∈ carrier := by
  apply (ae_map_iff (μ := streamLaw) (p := fun x ↦ x ∈ carrier)
    readStream_measurable.aemeasurable carrier_measurable).mpr
  filter_upwards [summable_charge] with ω hω
  obtain ⟨K, hK⟩ := exists_nat_gt (∑' i, charge i ω)
  exact Set.mem_iUnion.mpr ⟨K, ω, fun n ↦
    (hω.sum_le_tsum (range n) (fun i _ ↦ charge_nonneg i ω)).trans hK.le, rfl⟩

/-- Almost every sample is read by deleting a zero-density set of odd primes. -/
theorem ae_primeSample : ∀ᵐ x ∂biasMeasure, SparseDeletion.primeSample x := by
  filter_upwards [carrier_full] with x hx
  obtain ⟨K, ω, hω, rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨Nat.nth (keep ω), bounded_sparse hω, rfl⟩

end RokickiConstant.EvenSquares
