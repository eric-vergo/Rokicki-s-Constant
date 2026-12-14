/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCovarianceTargets
import Mathlib.Data.Int.CardIntervalMod

/-! # A constant error in each pair of test correlations -/

open Finset
namespace RokickiConstant.MarkedMoments

private theorem scaled_residue (Z v : ℕ) {q : ℕ} (hq : 0 < q) :
    |(q : ℝ) * #{x ∈ range Z | x ≡ v [MOD q]} - Z| ≤ q := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hq]
  have h : (Z % q : ℕ) + (q : ℝ) * (Z / q : ℕ) = Z := by
    exact_mod_cast Nat.mod_add_div Z q
  have hm : ((Z % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt Z hq
  have hn : 0 ≤ ((Z % q : ℕ) : ℝ) := Nat.cast_nonneg _
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem divisible_offset {q i : ℕ} (hi : i < q) (x : ℕ) :
    q ∣ x+i ↔ x ≡ q-i [MOD q] := by
  have hz : q-i+i ≡ 0 [MOD q] := by
    rw [Nat.sub_add_cancel hi.le, Nat.modEq_zero_iff_dvd]
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ Nat.ModEq.add_right_cancel' i (h.trans hz.symm),
    fun h ↦ (h.add_right i).trans hz⟩

private theorem single_count (Z : ℕ) {q i : ℕ} (hi : i < q) :
    |(q : ℝ) * #{x ∈ range Z | q ∣ x+i} - Z| ≤ q := by
  simp_rw [divisible_offset hi]
  exact scaled_residue _ _ (by omega)

private theorem joint_count (Z : ℕ) {q r i j : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hi : i < q) (hj : j < r) :
    |(q : ℝ) * r * #{x ∈ range Z | q ∣ x+i ∧ r ∣ x+j} -
      (if q = r then if i = j then (q : ℝ)*Z else 0 else Z)| ≤ (q : ℝ)*r := by
  by_cases he : q = r
  · subst r
    by_cases hij : i = j
    · subst j
      simp only [and_self, ↓reduceIte]
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      exact mul_le_mul_of_nonneg_left (single_count Z hi) (Nat.cast_nonneg _)
    have hn (x : ℕ) : ¬(q ∣ x+i ∧ q ∣ x+j) := by
      rintro ⟨h₁,h₂⟩
      have hm : i ≡ j [MOD q] := Nat.ModEq.add_left_cancel' x
        ((Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm)
      exact hij (hm.eq_of_lt_of_lt hi hj)
    simp [hn, hij]
    positivity
  have hc := (Nat.coprime_primes hq hr).mpr he
  obtain ⟨v,ha,hb⟩ := Nat.chineseRemainder hc (q-i) (r-j)
  have heq (x : ℕ) : q ∣ x+i ∧ r ∣ x+j ↔ x ≡ v [MOD q*r] := by
    rw [divisible_offset hi, divisible_offset hj, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨fun h ↦ ⟨h.1.trans ha.symm, h.2.trans hb.symm⟩,
      fun h ↦ ⟨h.1.trans ha, h.2.trans hb⟩⟩
  simp only [he, ↓reduceIte, heq]
  simpa only [Nat.cast_mul] using scaled_residue Z v (Nat.mul_pos hq.pos hr.pos)

private theorem scaled_weight {q : ℕ} (hq : q.Prime) (a : ℕ) :
    (q - 1 : ℝ) * primeWeight q a = 1 - if q ∣ a then (q : ℝ) else 0 := by
  have hx : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hz := sub_ne_zero.mpr hx.ne'
  unfold primeWeight
  split
  · ring
  · rw [sub_zero, mul_one_div, div_self hz]

private theorem scaled_sum (Z i j : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
    (q - 1 : ℝ) * (r - 1 : ℝ) *
      (∑ x ∈ range Z, primeWeight q (x+i) * primeWeight r (x+j)) =
      (Z : ℝ) - q * (#{x ∈ range Z | q ∣ x+i} : ℝ) -
        r * (#{x ∈ range Z | r ∣ x+j} : ℝ) +
        q * r * (#{x ∈ range Z | q ∣ x+i ∧ r ∣ x+j} : ℝ) := by
  have he (x : ℕ) : (q - 1 : ℝ) * (r - 1 : ℝ) *
      (primeWeight q (x+i) * primeWeight r (x+j)) =
      1 - (if q ∣ x+i then (q : ℝ) else 0) - (if r ∣ x+j then (r : ℝ) else 0) +
        (if q ∣ x+i ∧ r ∣ x+j then (q : ℝ)*r else 0) := by
    rw [mul_mul_mul_comm, scaled_weight hq, scaled_weight hr]
    split_ifs <;> first | ring1 | tauto
  simp only [mul_sum, he, sum_add_distrib, sum_sub_distrib, ← sum_filter, sum_const,
    card_range, nsmul_eq_mul]
  ring

private theorem scaled_main (Z i j : ℕ) {q r : ℕ} (hq : q.Prime) :
    (q - 1 : ℝ) * (r - 1 : ℝ) * (Z * probeCovariance q r i j) =
      (if q = r then if i = j then (q : ℝ)*Z else 0 else Z) - Z := by
  have hn : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  unfold probeCovariance
  by_cases he : q = r
  · subst r
    simp only [↓reduceIte]
    have hz := sub_ne_zero.mpr hn.ne'
    split <;> field_simp [hz]
    ring
  simp [he]

theorem probeCovarianceLaw_proof : probeCovarianceLaw := by
  intro Z q r i j hq hr hi hj
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hs : (q : ℝ) + r + q * r ≤ (q - 1 : ℝ) * (r - 1 : ℝ) * 8 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hr')]
  have hp : 0 < (q - 1 : ℝ) * (r - 1 : ℝ) := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, mul_sub, scaled_main _ _ _ hq, scaled_sum _ _ _ hq hr,
    abs_of_pos hp]
  have ha := abs_le.mp (single_count Z hi)
  have hb := abs_le.mp (single_count Z hj)
  have hc := abs_le.mp (joint_count Z hq hr hi hj)
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hs]

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.probeCovarianceLaw_proof
