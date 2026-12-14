/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DiagonalMass
import research.RamanujanRace

/-! # Divisor convolution bounds for two weighted partial sums -/

open Finset ArithmeticFunction

namespace RokickiConstant.MarkedMoments

private noncomputable def scaledMass : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (d : ℝ) * diagonalMass d, by simp⟩

private theorem scaledMass_mult : scaledMass.IsMultiplicative := by
  refine ⟨by simp [scaledMass, diagonalMass], ?_⟩
  intro a b h
  simp only [scaledMass, coe_mk, diagonalMass_mult.2 h, Nat.cast_mul]
  ring

theorem diagonalMass_divisors (d : ℕ) :
    (d : ℝ) * diagonalMass d ≤ ∑ m ∈ d.divisors, diagonalMass m := by
  by_cases hs : Squarefree d
  · change scaledMass d ≤ _
    rw [← scaledMass_mult.prod_primeFactors hs,
      ← diagonalMass_mult.prodPrimeFactors_one_add_of_squarefree hs]
    apply le_of_eq
    apply prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hn : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp'.ne_one)
    simp [scaledMass, diagonalMass_squarefree hp'.squarefree, Nat.totient_prime hp',
      Nat.cast_sub hp'.one_le]
    field_simp
    ring
  · rw [diagonalMass_zero hs, mul_zero]
    exact sum_nonneg fun m _ ↦ diagonalMass_nonneg m

theorem diagonalMass_submult (a b : ℕ) :
    diagonalMass (a*b) ≤ diagonalMass a * diagonalMass b := by
  by_cases h : Squarefree (a*b)
  · exact (diagonalMass_mult.2 (Nat.squarefree_mul_iff.mp h).1).le
  · rw [diagonalMass_zero h]
    exact mul_nonneg (diagonalMass_nonneg _) (diagonalMass_nonneg _)

theorem quotient_sum_le {R : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    (m : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ d ∈ S.filter (m ∣ ·), f (d/m) ≤ ∑ d ∈ Icc 1 R, f d := by
  let T := S.filter (m ∣ ·)
  have hi : Set.InjOn (fun d ↦ d/m) T := by
    intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (m * ·) he).trans hb')
  have ht : T.image (fun d ↦ d/m) ⊆ Icc 1 R := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
    obtain ⟨hd', hmd⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdR⟩ := mem_Icc.mp (hs hd')
    have hp : 0 < d / m := Nat.pos_of_ne_zero fun he ↦ by
      have := Nat.mul_div_cancel' hmd
      rw [he, mul_zero] at this
      omega
    exact mem_Icc.mpr ⟨hp, (Nat.div_le_self _ _).trans hdR⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := f) ht (fun d _ _ ↦ hf d)
  rw [sum_image hi] at he
  exact he

private theorem convolution_bound (R : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hm : ∀ a b, f (a*b) ≤ f a * f b)
    (hg : ∀ m, diagonalMass m * f m ≤ (diagonalMass m)^2) :
    ∑ d ∈ Icc 1 R, (d : ℝ) * diagonalMass d * f d ≤
      Real.exp 2 * ∑ d ∈ Icc 1 R, f d := by
  let S := Icc 1 R
  have hd (d : ℕ) (h : d ∈ S) : d.divisors = S.filter (· ∣ d) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    ext m
    rw [Nat.mem_divisors, mem_filter]
    exact ⟨fun ⟨hm',_⟩ ↦ ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hm' h₁,
      (Nat.le_of_dvd h₁ hm').trans h₂⟩,hm'⟩, fun ⟨_,hm'⟩ ↦ ⟨hm',by omega⟩⟩
  calc
    _ ≤ ∑ d ∈ S, ∑ m ∈ S, if m ∣ d then diagonalMass m * f d else 0 := by
      apply sum_le_sum
      intro d h
      rw [← sum_filter, ← hd d h, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (diagonalMass_divisors d) (hf d)
    _ ≤ ∑ m ∈ S, (diagonalMass m)^2 * ∑ d ∈ S, f d := by
      rw [sum_comm]
      apply sum_le_sum
      intro m _
      rw [← sum_filter]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (quotient_sum_le (R := R)
        (S := S) (by exact Subset.rfl) m f hf) (sq_nonneg _))
      rw [mul_sum]
      apply sum_le_sum
      intro d hd'
      have he := hm m (d/m)
      rw [Nat.mul_div_cancel' (mem_filter.mp hd').2] at he
      refine (mul_le_mul_of_nonneg_left he (diagonalMass_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg _) (hf _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (diagonalMass_sq_sum R) (sum_nonneg fun d _ ↦ hf d)

theorem diagonalMass_sum (R : ℕ) :
    ∑ d ∈ Icc 1 R, diagonalMass d ≤ Real.exp 2 * harmonic R := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine le_trans ?_ (convolution_bound R (fun d ↦ (d : ℝ)⁻¹) (fun d ↦ by positivity)
    (fun a b ↦ by simp [mul_comm]) ?_)
  · apply sum_le_sum
    intro d hd
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hd).1)
    exact le_of_eq (by field_simp)
  · intro m
    by_cases hs : Squarefree m
    · rw [sq]
      apply mul_le_mul_of_nonneg_left _ (diagonalMass_nonneg _)
      rw [diagonalMass_squarefree hs, one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hs.ne_zero.bot_lt)
        (by exact_mod_cast Nat.totient_le m) |>.trans_eq (one_div _)
        |>.trans' (one_div _).symm.le
    · simp [diagonalMass_zero hs]

theorem diagonalMass_weighted_sq_sum (R : ℕ) :
    ∑ d ∈ Icc 1 R, (d : ℝ) * (diagonalMass d)^2 ≤ Real.exp 2 * (Real.exp 2 * harmonic R) := by
  simp_rw [sq, ← mul_assoc]
  rw [mul_assoc]
  exact (convolution_bound R diagonalMass diagonalMass_nonneg diagonalMass_submult
    (fun m ↦ (sq _).symm.le)).trans
      (mul_le_mul_of_nonneg_left (diagonalMass_sum R) (Real.exp_pos _).le)

end RokickiConstant.MarkedMoments
