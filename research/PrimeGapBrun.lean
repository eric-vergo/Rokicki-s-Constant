/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleUpperBound
import Mathlib.Analysis.PSeries

/-! # Reciprocal mass of primes with bounded weighted gap tails -/

open Finset Filter Real
open scoped Topology

namespace RokickiConstant.PrimeGapDensity

open PNT PrimeTupleSelberg

/-- Log-weighted reciprocal mass at one prime start. -/
noncomputable def boundedStartWeight (B : ℝ) (s p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ boundedStarts B p then Real.log p ^ s / p else 0

/-- Every fixed nonnegative integer log weight gives a summable series. -/
def boundedStartsBrun : Prop :=
  ∀ (B : ℝ) (s : ℕ), Summable (boundedStartWeight B s)

private theorem weight_nonneg (B : ℝ) (s p : ℕ) : 0 ≤ boundedStartWeight B s p := by
  unfold boundedStartWeight
  split
  · rename_i hp
    exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)) _) (by positivity)
  · exact le_rfl

private noncomputable def shell (B : ℝ) (s j : ℕ) : ℝ :=
  ∑ p ∈ Ico (2 ^ j) (2 ^ (j + 1)), boundedStartWeight B s p

private theorem shell_le {B : ℝ} {s j : ℕ} {C : ℝ}
    (h : (primeCount (boundedStarts B) (2 ^ (j + 1)) : ℝ) *
      Real.log ((2 : ℕ) ^ (j + 1)) ^ (s + 2) / (2 : ℕ) ^ (j + 1) ≤ C) :
    shell B s j ≤ (2 * C / Real.log 2 ^ 2) * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  classical
  let L : ℕ := 2 ^ j
  let X : ℕ := 2 ^ (j + 1)
  let V := (Ico L X).filter fun p ↦ p.Prime ∧ boundedStarts B p
  have hL : (0 : ℝ) < L := by dsimp [L]; positivity
  have hX : (X : ℝ) = 2 * L := by simp [X, L, pow_succ, mul_comm]
  have hlogX : Real.log (X : ℝ) = (j + 1) * Real.log 2 := by
    dsimp [X]
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  have hlog : 0 < Real.log (X : ℝ) := by rw [hlogX]; positivity
  have hcard : V.card ≤ primeCount (boundedStarts B) X := by
    unfold primeCount
    apply card_le_card
    intro p hp
    obtain ⟨hpx, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hpx).2, hpp⟩
  have hsum : shell B s j = ∑ p ∈ V, Real.log (p : ℝ) ^ s / p := by
    exact (sum_filter _ _).symm
  have hc : (primeCount (boundedStarts B) X : ℝ) * Real.log (X : ℝ) ^ (s + 2) / X ≤ C := by
    simpa [X] using h
  rw [hsum]
  calc
    _ ≤ ∑ _p ∈ V, Real.log (X : ℝ) ^ s / L := by
      apply sum_le_sum
      intro p hp
      obtain ⟨⟨hlo, hhi⟩, hpr, _⟩ := (by simpa only [V, mem_filter, mem_Ico] using hp :
        (L ≤ p ∧ p < X) ∧ p.Prime ∧ boundedStarts B p)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
      have hpX : (p : ℝ) ≤ X := by exact_mod_cast hhi.le
      have hpL : (L : ℝ) ≤ p := by exact_mod_cast hlo
      exact (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg hp1) (Real.log_le_log hp0 hpX) _) hp0.le).trans
          (div_le_div_of_nonneg_left (by positivity) hL hpL)
    _ ≤ (primeCount (boundedStarts B) X : ℝ) * (Real.log (X : ℝ) ^ s / L) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 2 * ((primeCount (boundedStarts B) X : ℝ) * Real.log (X : ℝ) ^ (s + 2) / X) /
          Real.log (X : ℝ) ^ 2 := by
      rw [pow_add, ← mul_div_assoc 2, div_div, show (X : ℝ) * Real.log (X : ℝ) ^ 2 =
        (2 * L) * Real.log (X : ℝ) ^ 2 from congrArg (· * Real.log (X : ℝ) ^ 2) hX]
      field_simp [hlog.ne']
    _ ≤ 2 * C / Real.log (X : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
    _ = _ := by
      rw [hlogX, mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv]
      push_cast
      rfl

private theorem eventually_shell_le (B : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      shell B s j ≤ C * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  obtain ⟨C, hC⟩ := boundedGapSieveRate_proof B (s + 1)
  have hd : Tendsto (fun j : ℕ ↦ (2 : ℕ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨2 * max C 0 / Real.log 2 ^ 2, by positivity, ?_⟩
  filter_upwards [hd hC] with j hh
  apply shell_le
  change (primeCount (boundedStarts B) (2 ^ (j + 1)) : ℝ) *
    Real.log (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) ^ (s + 2) /
      (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) ≤ C at hh
  exact (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh : _ ≤ C).trans (le_max_left C 0)

private theorem summable_shell (B : ℝ) (s : ℕ) : Summable (shell B s) := by
  obtain ⟨C, _, hC⟩ := eventually_shell_le B s
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hC
  apply (summable_nat_add_iff J).mp
  have hs : Summable (fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hs' := (summable_nat_add_iff (J + 1)).mpr hs
  have hg := hs'.mul_left C
  apply Summable.of_nonneg_of_le (f := fun j ↦
    C * ((((j + J + 1 : ℕ) : ℝ) ^ 2)⁻¹)) _ _ ?_
  · intro j
    exact sum_nonneg fun p _ ↦ weight_nonneg B s p
  · intro j
    exact hJ (j + J) (by omega)
  · simpa only [Nat.add_assoc] using hg

private theorem sum_le_shells (B : ℝ) (s : ℕ) (U : Finset ℕ) :
    ∑ p ∈ U, boundedStartWeight B s p ≤ ∑ j ∈ (U.filter (0 < ·)).image (Nat.log 2), shell B s j := by
  classical
  let V := U.filter (0 < ·)
  let level := Nat.log 2
  have hV : ∑ p ∈ U, boundedStartWeight B s p = ∑ p ∈ V, boundedStartWeight B s p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    split
    · rfl
    · have hp0 : p = 0 := by omega
      simp [hp0, boundedStartWeight]
  rw [hV, ← sum_fiberwise_of_maps_to (t := V.image level) (g := level)
    (fun p hp ↦ mem_image_of_mem level hp)]
  apply sum_le_sum
  intro j hj
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ weight_nonneg B s p)
  intro p hp
  obtain ⟨hpV, hlev⟩ := mem_filter.mp hp
  have hp0 : p ≠ 0 := (mem_filter.mp hpV).2.ne'
  change Nat.log 2 p = j at hlev
  exact mem_Ico.mpr
    ⟨hlev ▸ Nat.pow_log_le_self 2 hp0, hlev ▸ Nat.lt_pow_succ_log_self (by decide) p⟩

/-- Sum the disjoint dyadic intervals using the unconditional logarithmic count. -/
theorem boundedStartsBrun_proof : boundedStartsBrun := by
  classical
  intro B s
  have hs := summable_shell B s
  apply summable_of_sum_le (weight_nonneg B s) (c := ∑' j, shell B s j)
  intro U
  exact (sum_le_shells B s U).trans
    (hs.sum_le_tsum _ (fun j _ ↦ sum_nonneg fun p _ ↦ weight_nonneg B s p))

/-- In particular, the reciprocals of the actual bounded-tail starting primes are summable. -/
theorem summable_boundedStartReciprocals (B : ℝ) :
    Summable (fun p : {p : ℕ | p.Prime ∧ boundedStarts B p} ↦ ((p.val : ℝ)⁻¹)) := by
  classical
  exact ((boundedStartsBrun_proof B 0).subtype _).congr fun p ↦ by
    have hp : p.val.Prime ∧ boundedStarts B p.val := p.property
    simp [boundedStartWeight, hp, one_div]

/-- Real powers of the logarithm are interpreted only at the prime starts. -/
noncomputable def boundedStartRealWeight (B t : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ boundedStarts B p then (Real.log p) ^ t / p else 0

private theorem realWeight_nonneg (B t : ℝ) (p : ℕ) :
    0 ≤ boundedStartRealWeight B t p := by
  unfold boundedStartRealWeight
  split
  · rename_i hp
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)) _)
      (by positivity)
  · exact le_rfl

private theorem realWeight_eventually_le (B t : ℝ) :
    ∀ᶠ p : ℕ in atTop, boundedStartRealWeight B t p ≤ boundedStartWeight B ⌈t⌉₊ p := by
  classical
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 1] with p hp
  unfold boundedStartRealWeight boundedStartWeight
  split
  · rw [← Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp (Nat.le_ceil t))
      (by positivity)
  · exact le_rfl

/-- Summability holds for each fixed real logarithmic exponent. -/
theorem summable_boundedStartRealWeight (B t : ℝ) : Summable (boundedStartRealWeight B t) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (realWeight_eventually_le B t)
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun p ↦ realWeight_nonneg B t (p + N))
    (fun p ↦ hN (p + N) (by omega))
  exact (summable_nat_add_iff N).mpr (boundedStartsBrun_proof B ⌈t⌉₊)

/-- Every prescribed nonnegative logarithmic power bounds the tail, with a
constant depending on the weight and the prescribed power. -/
theorem boundedStartRealWeight_remainder_le_log_rpow (B t A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      (∑' p : ℕ, if X ≤ p then boundedStartRealWeight B t p else 0) ≤
        C / (Real.log X) ^ A := by
  refine ⟨∑' p, boundedStartRealWeight B (t + A) p, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hlX : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hs : Summable (fun p : ℕ ↦ if X ≤ p then boundedStartRealWeight B t p else 0) :=
    Summable.of_nonneg_of_le (by intro p; split <;> simp [realWeight_nonneg])
      (by intro p; split <;> simp [realWeight_nonneg]) (summable_boundedStartRealWeight B t)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlX A)).mpr
  rw [← tsum_mul_right]
  apply (hs.mul_right _).tsum_le_tsum _ (summable_boundedStartRealWeight B (t + A))
  intro p
  split_ifs with hp
  · have hlp := Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast hp : (X : ℝ) ≤ p)
    unfold boundedStartRealWeight
    split
    · rw [div_mul_eq_mul_div, Real.rpow_add (hlX.trans_le hlp)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlX.le hlp hA) (Real.rpow_nonneg (hlX.trans_le hlp).le _)
    · rw [zero_mul]
  · simpa only [zero_mul] using realWeight_nonneg B (t + A) p

/-- The inverse-logarithmic case of the remainder bound. -/
theorem boundedStartRealWeight_remainder_le (B t : ℝ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      (∑' p : ℕ, if X ≤ p then boundedStartRealWeight B t p else 0) ≤ C / Real.log X := by
  simpa only [Real.rpow_one] using boundedStartRealWeight_remainder_le_log_rpow B t 1 zero_le_one

/-- The inverse-logarithmic bound for the natural-power formulation. -/
theorem boundedStartWeight_remainder_le (B : ℝ) (s : ℕ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      (∑' p : ℕ, if X ≤ p then boundedStartWeight B s p else 0) ≤ C / Real.log X := by
  simpa only [boundedStartRealWeight, boundedStartWeight, Real.rpow_natCast] using
    boundedStartRealWeight_remainder_le B s

end RokickiConstant.PrimeGapDensity

#print axioms RokickiConstant.PrimeGapDensity.boundedStartsBrun_proof
#print axioms RokickiConstant.PrimeGapDensity.summable_boundedStartReciprocals
#print axioms RokickiConstant.PrimeGapDensity.boundedStartWeight_remainder_le
#print axioms RokickiConstant.PrimeGapDensity.boundedStartRealWeight_remainder_le
#print axioms RokickiConstant.PrimeGapDensity.boundedStartRealWeight_remainder_le_log_rpow
