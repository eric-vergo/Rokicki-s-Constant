/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorBridgeTargets

/-! # Expanding a collision by binary characters -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open DampedRace GapWords

private noncomputable def bit (m n i a : ℕ) : Bit :=
  digits (m+i+a) - digits (n+i+a)

private noncomputable def factor (J : Finset ℕ) (m n i : ℕ) : ℝ :=
  marked J (m+i) * marked J (n+i)

private theorem factor_eq (J : Finset ℕ) (m n i : ℕ) :
    factor J m n i = ∏ a ∈ J, sign (bit m n i a) := by
  rw [factor,marked_eq,marked_eq,character,character,← prod_mul_distrib]
  exact prod_congr rfl fun a _ ↦ by rw [bit, sign_diff, mul_comm]

private theorem compare_words (m n i j r : ℕ) :
    (if word m n i r = word m n j r then (1:ℝ) else 0) * 2^r =
      ∑ J ∈ (range r).powerset, factor J m n i * factor J m n j := by
  simp only [factor_eq,← prod_mul_distrib,← prod_add_one]
  split
  · rename_i h
    have he (a) (ha : a ∈ range r) :
        sign (bit m n i a) * sign (bit m n j a) + 1 = 2 := by
      have hi : bit m n i a = bit m n j a := congrFun h ⟨a,mem_range.mp ha⟩
      rw [hi,← sq,← sq_abs,abs_sign]
      norm_num
    rw [prod_congr rfl he, prod_const, card_range, one_mul]
  · rename_i h
    obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [zero_mul]
    refine (prod_eq_zero (mem_range.mpr a.isLt) ?_).symm
    have hne : bit m n j a ≠ bit m n i a := Ne.symm ha
    rw [← sign_diff,sign,ite_eq_right (sub_ne_zero.mpr hne)]
    norm_num

private theorem count_eq (L m n r : ℕ) :
    (∑ i ∈ range L, ∑ j ∈ range L,
      if word m n i r = word m n j r then (1:ℝ) else 0) * 2^r =
      ∑ J ∈ (range r).powerset, (∑ i ∈ range L, factor J m n i)^2 := by
  simp only [sum_mul,compare_words]
  simp only [sum_comm (s := range L) (t := (range r).powerset)]
  apply sum_congr rfl
  intro J _
  rw [sq,sum_mul]
  exact sum_congr rfl fun i _ ↦ (mul_sum ..).symm

theorem signExpansion_proof : signExpansion := by
  intro L m k r hL
  have he (J : Finset ℕ) :
      DampedRace.score J 1 L m k = (∑ i ∈ range L, factor J m (m+(k+1)) i) / L := by
    simp [DampedRace.score,factor]
  have ht : collision L m (m+(k+1)) r * 2^r =
      ∑ J ∈ (range r).powerset, DampedRace.score J 1 L m k ^ 2 := by
    simp only [he,div_pow,← sum_div,collision,div_mul_eq_mul_div,count_eq]
  rw [← sum_filter_add_sum_filter_not _ Finset.Nonempty] at ht
  have hs : ((range r).powerset.filter fun J ↦ ¬J.Nonempty) = {∅} := by
    ext J
    simp
    grind
  rw [hs, sum_singleton, he] at ht
  have h0 : (∑ i ∈ range L, factor ∅ m (m+(k+1)) i) / L = 1 := by
    simp [factor,marked,hL.ne']
  rw [h0,one_pow] at ht
  rw [div_pow, one_pow]
  field_simp
  linarith

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.signExpansion_proof
