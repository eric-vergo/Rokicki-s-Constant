/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareMeasurable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-! # Fluctuations of the number of zero residues -/

open MeasureTheory ProbabilityTheory Finset
namespace RokickiConstant.EvenSquares

/-- Zero at the coordinate of the ith odd prime. -/
def zeroResidue (i : ℕ) : Set Stream := {ω | ω (i + 1) = 0}

theorem zeroResidue_measurable (i : ℕ) : MeasurableSet (zeroResidue i) :=
  (measurable_pi_apply _) (measurableSet_singleton _)

noncomputable def hit (i : ℕ) : Stream → ℝ :=
  (zeroResidue i).indicator (fun _ ↦ 1)

theorem hit_mem (i : ℕ) : MemLp (hit i) 2 streamLaw :=
  (memLp_const (1 : ℝ)).indicator (zeroResidue_measurable i)

theorem hit_mean (i : ℕ) : ∫ ω, hit i ω ∂streamLaw = (oddPrime i : ℝ)⁻¹ := by
  rw [hit, integral_indicator_const (1 : ℝ) (zeroResidue_measurable i), smul_eq_mul,
    mul_one, Measure.real,
    zeroResidue, coord_zero, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rfl

private theorem hit_variance (i : ℕ) :
    variance (hit i) streamLaw ≤ (oddPrime i : ℝ)⁻¹ := by
  have he : hit i ^ 2 = hit i := by
    ext ω
    simp [hit, Set.indicator]
  refine (variance_le_expectation_sq (hit_mem i).1).trans_eq ?_
  rw [he, hit_mean]

private theorem hit_indep {i j : ℕ} (h : i ≠ j) : IndepFun (hit i) (hit j) streamLaw := by
  let f (i : ℕ) := ({x : ZMod (base i) | x = 0}).indicator (fun _ ↦ (1 : ℝ))
  have hin := iIndepFun_infinitePi (P := coordinate) (X := f)
    (fun i ↦ measurable_of_countable _)
  unfold streamLaw
  exact hin.indepFun (show i + 1 ≠ j + 1 by omega)

/-- Expected number of zero residues in an arbitrary finite set of odd coordinates. -/
noncomputable def expected (S : Finset ℕ) : ℝ := ∑ i ∈ S, (oddPrime i : ℝ)⁻¹

theorem hits_mean (S : Finset ℕ) :
    (∫ ω, (∑ i ∈ S, hit i) ω ∂streamLaw) = expected S := by
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ ↦ (hit_mem i).integrable (by norm_num))]
  simp only [hit_mean, expected]

theorem hits_variance (S : Finset ℕ) :
    variance (∑ i ∈ S, hit i) streamLaw ≤ expected S := by
  rw [IndepFun.variance_sum (fun i _ ↦ hit_mem i) (fun _ _ _ _ h ↦ hit_indep h)]
  exact sum_le_sum fun i _ ↦ hit_variance i

open Classical in
/-- In a finite sample the number of skipped tests is at least the number
of zero residues minus the one possible shared representative. -/
theorem hits_le_deleted (S : Finset ℕ) (ω : Stream) :
    (∑ i ∈ S, hit i) ω ≤ 1 + (#{i ∈ S | ¬ keep ω i} : ℝ) := by
  classical
  let Z := S.filter fun i ↦ ω (i + 1) = 0
  have he : (∑ i ∈ S, hit i) ω = (Z.card : ℝ) := by
    simp only [Finset.sum_apply, hit, Set.indicator, zeroResidue, Set.mem_ofPred_eq, sum_boole, Z]
  rw [he]
  have h₁ : (Z.filter (keep ω)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hki⟩ := mem_filter.mp hi
    obtain ⟨hj, hkj⟩ := mem_filter.mp hj
    have hzi := (mem_filter.mp hi).2
    have hzj := (mem_filter.mp hj).2
    have hsi := hki.resolve_left (not_not.mpr hzi)
    have hsj := hkj.resolve_left (not_not.mpr hzj)
    exact le_antisymm (le_of_not_gt fun h ↦ hsi.2.2 j h hzj hsj.2.1)
      (le_of_not_gt fun h ↦ hsj.2.2 i h hzi hsi.2.1)
  have h₂ : (Z.filter fun i ↦ ¬ keep ω i).card ≤ (S.filter fun i ↦ ¬ keep ω i).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not] at h
  exact_mod_cast h

end RokickiConstant.EvenSquares
