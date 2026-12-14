/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCovariance

/-! # Energy of the prime-modulus window test -/

open Finset
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

private theorem probe_expansion (Z H : ℕ) :
    ∑ x ∈ range Z, ‖primeProbe H x‖^2 =
      ∑ q ∈ testPrimes H, ∑ i ∈ range H, ∑ r ∈ testPrimes H, ∑ j ∈ range H,
        quarterPair i j * ∑ x ∈ range Z, primeWeight q (x+i) * primeWeight r (x+j) := by
  have he (x : ℕ) : ‖primeProbe H x‖^2 = (primeProbe H x * conj (primeProbe H x)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [he]
  simp only [primeProbe, map_sum, sum_mul, mul_sum, Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  rw [mul_comm _ (conj _), map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, quarterPair]

private theorem covariance_row {q H i : ℕ} (hq : q ∈ testPrimes H) (hi : i ∈ range H) :
    ∑ r ∈ testPrimes H, ∑ j ∈ range H, |probeCovariance q r i j| ≤ 2 * (1 / (q - 1 : ℝ)) := by
  obtain ⟨hh,hp⟩ := mem_filter.mp hq
  have hn : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
  have ht : (H : ℝ) + 1 ≤ q := by exact_mod_cast (mem_Ioc.mp hh).1
  rw [sum_eq_single_of_mem q hq (by
    intro r _ hr
    simp [probeCovariance, Ne.symm hr])]
  calc
    _ ≤ ∑ j ∈ range H, ((if i = j then (1 : ℝ) / (q - 1 : ℝ) else 0) +
        1 / (q - 1 : ℝ)^2) := by
      apply sum_le_sum
      intro j _
      have hpos : 0 < (q - 1 : ℝ) := by linarith
      unfold probeCovariance
      split_ifs <;> simp [abs_of_pos hpos] <;> positivity
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
      simp only [hi, ↓reduceIte]
      field_simp [show 0 < (q : ℝ) - 1 by linarith]
      linarith

private theorem row_bound (Z : ℕ) {q H i : ℕ} (hq : q ∈ testPrimes H) (hi : i ∈ range H) :
    ∑ r ∈ testPrimes H, ∑ j ∈ range H,
      quarterPair i j * ∑ x ∈ range Z, primeWeight q (x+i) * primeWeight r (x+j) ≤
        Z * (2 * (1 / (q - 1 : ℝ))) + #(testPrimes H) * ((H : ℝ) * 8) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (covariance_row hq hi) (Nat.cast_nonneg Z)) le_rfl)
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [mul_sum]
  conv_rhs => rhs; rw [← nsmul_eq_mul, ← card_range H, ← sum_const]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨hq,hp⟩ := mem_filter.mp hq
  obtain ⟨hr,hrp⟩ := mem_filter.mp hr
  have hk := probeCovarianceLaw_proof Z q r i j hp hrp
    ((mem_range.mp hi).trans (mem_Ioc.mp hq).1) ((mem_range.mp hj).trans (mem_Ioc.mp hr).1)
  have hc : |quarterPair i j| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
  have ht := abs_add_le (↑Z * probeCovariance q r i j)
    ((∑ x ∈ range Z, primeWeight q (x+i) * primeWeight r (x+j)) - ↑Z * probeCovariance q r i j)
  rw [abs_mul (Z : ℝ) _, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Z), add_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl hk)

theorem primeProbeLaw_proof : primeProbeLaw := by
  intro Z H _
  rw [probe_expansion]
  refine le_trans (sum_le_sum fun _ hq ↦ sum_le_sum fun _ hi ↦ row_bound Z hq hi) ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_add, sum_add_distrib, ← mul_sum]
  exact le_of_eq (by ring)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeProbeLaw_proof
