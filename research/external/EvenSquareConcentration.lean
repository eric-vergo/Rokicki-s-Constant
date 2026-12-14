/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareVariance
import RokickiConstant.Chi4

/-! # Every positive-probability event experiences many deletions -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace RokickiConstant.EvenSquares

/-- Those streams in A missing digit i. -/
def missed (A : Set Stream) (i : ℕ) : Set Stream := {ω | ω ∈ A ∧ ¬ keep ω i}

theorem missed_measurable {A : Set Stream} (ha : MeasurableSet A) (i : ℕ) :
    MeasurableSet (missed A i) := by
  refine ha.inter (measurable_initial_set (n := i + 1) ?_)
  exact fun _ _ he h ↦ mt (keep_congr he (lt_add_one i)).mpr h

/-- Integrate the elementary pointwise second-moment bound on a restricted event. -/
theorem missed_lower {A : Set Stream} (ha : MeasurableSet A) (S : Finset ℕ)
    (hp : 0 < expected S) :
    streamLaw.real A * expected S ≤ 3 + 2 * ∑ i ∈ S, streamLaw.real (missed A i) := by
  classical
  let X := ∑ i ∈ S, hit i
  let m := expected S
  let Y (i : ℕ) := (missed A i).indicator (fun _ ↦ (1 : ℝ))
  have hi (i) : Integrable (Y i) streamLaw :=
    (integrable_const (1 : ℝ)).indicator (missed_measurable ha i)
  have hx : MemLp X 2 streamLaw := memLp_finsetSum' S (fun i _ ↦ hit_mem i)
  have hu := hits_variance S
  rw [variance_eq_integral hx.aemeasurable, hits_mean] at hu
  have hvar : Integrable (fun ω ↦ (X ω - m) ^ 2) streamLaw :=
    (hx.sub (memLp_const m)).integrable_sq
  have hy : Integrable (fun ω ↦ ∑ i ∈ S, Y i ω) streamLaw :=
    integrable_finsetSum S (fun i _ ↦ hi i)
  have hc : Integrable (fun ω ↦ 1 + ∑ i ∈ S, Y i ω) streamLaw :=
    (integrable_const _).add hy
  have hle : (∫ ω, A.indicator (fun _ ↦ m ^ 2) ω ∂streamLaw) ≤
      ∫ ω, (X ω - m) ^ 2 + 2 * m * (1 + ∑ i ∈ S, Y i ω) ∂streamLaw := by
    refine integral_mono ((integrable_const _).indicator ha)
      (hvar.add (((integrable_const _).add hy).const_mul _)) ?_
    intro ω
    dsimp only
    by_cases hw : ω ∈ A
    · have he : (∑ i ∈ S, Y i ω) = (#{i ∈ S | ¬ keep ω i} : ℝ) := by
        simp only [Y, Set.indicator, missed, Set.mem_ofPred_eq, hw, true_and, sum_boole]
      rw [Set.indicator_of_mem hw, he]
      have hs : X ω ≤ 1 + (#{i ∈ S | ¬ keep ω i} : ℝ) := hits_le_deleted S ω
      have hpos : 0 < m := hp
      nlinarith [sq_nonneg (X ω)]
    · have he : (∑ i ∈ S, Y i ω) = 0 := by simp [Y, missed, hw]
      rw [Set.indicator_of_notMem hw, he]
      have hpos : 0 < m := hp
      positivity
  rw [integral_indicator_const _ ha, smul_eq_mul, integral_add hvar
    (hc.const_mul (2 * m)), integral_const_mul, integral_add
      (integrable_const _) hy, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ ↦ hi i)] at hle
  have he (i) : (∫ ω, Y i ω ∂streamLaw) = streamLaw.real (missed A i) := by
    unfold Y
    rw [integral_indicator_const _ (missed_measurable ha i), smul_eq_mul, mul_one]
  simp_rw [he] at hle
  change (∫ ω, (X ω - m) ^ 2 ∂streamLaw) ≤ m at hu
  apply le_of_mul_le_mul_right _ hp
  unfold m at hle hu
  linarith

theorem large_expected (N : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ i ∈ S, N ≤ i) ∧ B < expected S := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun i ↦ (oddPrime i : ℝ)⁻¹) (fun _ ↦ by positivity)).mp not_summable_oddPrime_inv
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop N).and
    (hd.eventually (eventually_gt_atTop (B + expected (range N))))).exists
  refine ⟨range n \ range N, fun i hi ↦ le_of_not_gt fun hi' ↦
    (mem_sdiff.mp hi).2 (mem_range.mpr hi'), ?_⟩
  unfold expected at *
  rw [sum_sdiff_eq_sub (range_mono hn)]
  linarith

end RokickiConstant.EvenSquares
