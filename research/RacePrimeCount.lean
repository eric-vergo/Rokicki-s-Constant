/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RacePrimeCountTargets
import Mathlib.Algebra.BigOperators.Intervals

/-! # From reduced residue counts to the mixed shifted product -/

open Finset

namespace RokickiConstant.MarkedMoments

theorem shellPrimes_eq (n i : ℕ) :
    shellPrimes n i = if i.Prime ∧ oddPrime n ≤ i ∧ i < oddPrime (2*n) then 1 else 0 := by
  unfold shellPrimes
  split
  · rename_i h
    obtain ⟨hp, ha, hb⟩ := h
    have ht : 2 < i := (show 2 < oddPrime 0 by rw [oddPrime_zero]; decide).trans_le
      ((oddPrime_strictMono.monotone (Nat.zero_le n)).trans ha)
    have hi : ∃ k, i = oddPrime k := by
      have he := (Nat.nth_count hp).symm
      cases hk : Nat.count Nat.Prime i with
      | zero => rw [hk, Nat.nth_prime_zero_eq_two] at he; omega
      | succ k => exact ⟨k, by rwa [hk] at he⟩
    obtain ⟨k, rfl⟩ := hi
    have hk := oddPrime_strictMono.le_iff_le.mp ha
    have hk' := oddPrime_strictMono.lt_iff_lt.mp hb
    rw [sum_eq_single_of_mem (k-n) (mem_range.mpr (by omega))]
    · simp [Nat.add_sub_of_le hk]
    · intro j _ hj
      simp [show oddPrime k ≠ oddPrime (n+j) from oddPrime_strictMono.injective.ne (by omega)]
  · rename_i h
    apply sum_eq_zero
    intro j hj
    have hn : i ≠ oddPrime (n+j) := by
      intro he
      subst i
      exact h ⟨prime_oddPrime _, oddPrime_strictMono.monotone (by omega),
        oddPrime_strictMono (by have := mem_range.mp hj; omega)⟩
    simp [hn]

private noncomputable def inClass (n d a i : ℕ) : ℝ :=
  if i ≡ a [MOD d] then shellPrimes n i else 0

private theorem inClass_card (n Y Z d a : ℕ) (hy : oddPrime n ≤ Y) (hz : Z ≤ oddPrime (2*n)) :
    ∑ i ∈ Ico Y Z, inClass n d a i =
      (#{i ∈ intervalPrimes Y Z | i ≡ a [MOD d]} : ℝ) := by
  rw [intervalPrimes, filter_filter, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  simp only [inClass, shellPrimes_eq, hy.trans h1, h2.trans_le hz, and_true]
  split_ifs <;> tauto

private theorem range_shift (n d a Y Z h : ℕ) (hyz : Y ≤ Z) :
    |(∑ i ∈ Ico (Y+h) (Z+h), inClass n d a i) - ∑ i ∈ Ico Y Z, inClass n d a i| ≤
      2 * (h : ℝ) := by
  have he (x : ℕ) : |∑ i ∈ Ico x (x+h), inClass n d a i| ≤ (h : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Ico x (x+h), (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [inClass, shellPrimes_eq]
        split_ifs <;> norm_num
      _ = _ := by simp
  have hr := abs_sub (∑ i ∈ Ico Z (Z+h), inClass n d a i)
    (∑ i ∈ Ico Y (Y+h), inClass n d a i)
  have hb := hr.trans (add_le_add (he Z) (he Y))
  rw [sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ (by omega)] at hb ⊢
  rw [two_mul, show (∑ i ∈ range (Z+h), inClass n d a i) -
      (∑ i ∈ range (Y+h), inClass n d a i) -
      ((∑ i ∈ range Z, inClass n d a i) - ∑ i ∈ range Y, inClass n d a i) =
      (∑ i ∈ range (Z+h), inClass n d a i) - (∑ i ∈ range Z, inClass n d a i) -
      ((∑ i ∈ range (Y+h), inClass n d a i) - ∑ i ∈ range Y, inClass n d a i) by ring]
  exact hb

private theorem class_error (n Y Z d a : ℕ) (E : ℝ)
    (hy : oddPrime n ≤ Y) (hz : Z ≤ oddPrime (2*n))
    (hE : 0 ≤ E) (ha : primeDiscrepancy Y Z d E) :
    |(∑ i ∈ Ico Y Z, inClass n d a i) - (intervalPrimes Y Z).card * reducedDensity d a| ≤
      E + 1 := by
  rw [inClass_card _ _ _ _ _ hy hz]
  by_cases hc : d.Coprime a
  · rw [reducedDensity, ite_eq_left hc, mul_one_div]
    exact (ha a hc).trans (by linarith)
  · have hs : {i ∈ intervalPrimes Y Z | i ≡ a [MOD d]} ⊆ {a.gcd d} := by
      intro i hi
      obtain ⟨hp, hm⟩ := mem_filter.mp hi
      have hd := (Nat.dvd_prime (mem_filter.mp hp).2).mp (Nat.gcd_dvd_left i d)
      rw [mem_singleton, ← hm.gcd_eq]
      exact (hd.resolve_left fun he ↦ hc
        (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, ← hm.gcd_eq, he]))).symm
    have hcard : (#{i ∈ intervalPrimes Y Z | i ≡ a [MOD d]} : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hs).trans_eq (card_singleton _)
    simpa [reducedDensity, hc] using hcard.trans (show (1 : ℝ) ≤ E + 1 by linarith)


private theorem mixed_count (n Y Z d h : ℕ) (c : ℝ) (hd : 0 < d)
    (hz : Z ≤ oddPrime (2*n)) (hh : h ≤ Y) :
    symShift (oddPrime (2*n)) (shellPrimes n) (progressionTest Y Z c d) h =
      ((∑ i ∈ Ico (Y-h) (Z-h), inClass n d (h*(d-1)) i) +
        ∑ i ∈ Ico (Y+h) (Z+h), inClass n d h i) * c / 2 := by
  let T := oddPrime (2*n)
  let a := h * (d-1)
  have ha : a + h ≡ 0 [MOD d] := by
    rw [Nat.modEq_zero_iff_dvd, show a + h = h * d by
      unfold a
      rw [← Nat.mul_succ, show (d - 1).succ = d by omega]]
    exact dvd_mul_left _ _
  have he (i : ℕ) : d ∣ i+h ↔ i ≡ a [MOD d] :=
    ⟨fun hi ↦ Nat.ModEq.add_right_cancel' h ((Nat.modEq_zero_iff_dvd.mpr hi).trans ha.symm),
      fun hi ↦ Nat.modEq_zero_iff_dvd.mp ((hi.add_right h).trans ha)⟩
  have hf (i : ℕ) : d ∣ i ↔ i+h ≡ h [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hi ↦ by simpa using hi.add_right h,
      fun hi ↦ Nat.ModEq.add_right_cancel' h (by simpa using hi)⟩
  have hfwd (i : ℕ) :
      (if i+h < T then shellPrimes n i * progressionTest Y Z c d (i+h) else 0) =
      (if i ∈ Ico (Y-h) (Z-h) then inClass n d a i else 0) * c := by
    by_cases hu : i ≡ a [MOD d]
    · simp only [progressionTest, inClass, he, mem_Ico, T, hu, and_true, ↓reduceIte]
      split_ifs <;> first | omega | ring
    · simp [progressionTest, inClass, he, hu]
  have hbwd (i : ℕ) :
      (if i+h < T then shellPrimes n (i+h) * progressionTest Y Z c d i else 0) =
      (if i ∈ Ico Y Z then inClass n d h (i+h) else 0) * c := by
    by_cases hi : i+h < T
    · simp only [hi, ↓reduceIte, progressionTest, inClass, hf, ite_mul, ite_and, zero_mul, mul_ite, mul_zero]
    · have hp : shellPrimes n (i+h) = 0 := by
        rw [shellPrimes_eq, ite_eq_right (fun he ↦ hi he.2.2)]
      simp [hi, inClass, hp]
  have hs (i : ℕ) :
      (if i+h < T then shellPrimes n i * progressionTest Y Z c d (i+h) +
        shellPrimes n (i+h) * progressionTest Y Z c d i else 0) =
      ((if i ∈ Ico (Y-h) (Z-h) then inClass n d a i else 0) +
        if i ∈ Ico Y Z then inClass n d h (i+h) else 0) * c := by
    rw [add_mul, ← hfwd, ← hbwd]
    split <;> simp
  unfold symShift
  unfold T at hs
  simp_rw [hs]
  rw [← sum_mul, sum_add_distrib, ← sum_filter, ← sum_filter,
    show ((range T).filter fun i ↦ i ∈ Ico (Y-h) (Z-h)) = Ico (Y-h) (Z-h) by
      ext i; simp only [mem_filter, mem_range, mem_Ico, T]; omega,
    show ((range T).filter fun i ↦ i ∈ Ico Y Z) = Ico Y Z by
      ext i; simp only [mem_filter, mem_range, mem_Ico, T]; omega,
    sum_Ico_add' (inClass n d h)]

theorem mixedErrorLaw_proof : mixedErrorLaw := by
  intro n Y Z d h c E hd hy hyz hz hh hc hE ha
  let a := h * (d-1)
  have hdens : reducedDensity d a = reducedDensity d h := by
    have hu : d.Coprime (d-1) := (Nat.coprime_self_sub_right hd).mpr (Nat.coprime_one_right _)
    have huv : d.Coprime a ↔ d.Coprime h := by
      rw [show a = h * (d-1) from rfl, Nat.coprime_mul_iff_right]
      exact and_iff_left hu
    unfold reducedDensity
    split_ifs <;> tauto
  have hfwd := range_shift n d a (Y-h) (Z-h) h (by omega)
  rw [Nat.sub_add_cancel hh, Nat.sub_add_cancel (hh.trans hyz)] at hfwd
  have hbwd := range_shift n d h Y Z h hyz
  have hu := class_error n Y Z d a E hy hz hE ha
  rw [hdens] at hu
  have hv := class_error n Y Z d h E hy hz hE ha
  let U := ∑ i ∈ Ico (Y-h) (Z-h), inClass n d a i
  let V := ∑ i ∈ Ico (Y+h) (Z+h), inClass n d h i
  let W := (intervalPrimes Y Z).card * reducedDensity d h
  have hm : |(U + V) / 2 - W| ≤ E + 1 + 2 * (h : ℝ) := by
    rw [abs_le] at hfwd hbwd hu hv ⊢
    unfold U V W
    constructor <;> linarith
  unfold mixedError shellShift
  rw [mixed_count _ _ _ _ _ _ hd hz hh]
  change |(U+V) * c / 2 / n - c * (intervalPrimes Y Z).card / n * reducedDensity d h| ≤ _
  rw [show (U+V) * c / 2 / n - c * (intervalPrimes Y Z).card / n * reducedDensity d h =
    c * ((U+V) / 2 - W) / n by unfold W; ring,
    abs_div, abs_mul, abs_of_nonneg hc, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) (Nat.cast_nonneg _)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.mixedErrorLaw_proof
