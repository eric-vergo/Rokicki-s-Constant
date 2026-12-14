/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedReturnTargets
import research.MixedPower

/-! # From binary–ternary returns to symmetric approximations -/

open Finset Filter Real
namespace RokickiConstant.MixedPower

private theorem outside_bound (S : Finset ℕ) {a : ℤ} (ha : a ≠ 0) :
    (outside S a : ℝ) ≤ |(a : ℝ)| := by
  have hn := Int.natAbs_ne_zero.mpr ha
  have hu : outside S a ≤ a.natAbs := by
    unfold outside
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm.le
    exact prod_le_prod_of_subset_of_one_le sdiff_subset
      fun p hp _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  simpa using (Nat.cast_le (α := ℝ)).mpr hu

private theorem return_numerator {D : ℕ} {x δ : ℝ} {a : ℤ} (hδ : 0 < δ)
    (hd : 1 ≤ (D:ℝ)) (hx : 1 < |x| * D) (hc : |x| + 1 ≤ (D:ℝ)^(δ/2))
    (he : |D*x - a| ≤ 1 / (D:ℝ)^δ) :
    a ≠ 0 ∧ |x - a / (D:ℝ)| * (outside {2,3} a : ℝ) ≤ 1 / (D:ℝ)^(δ/2) := by
  have hd₀ : 0 < (D:ℝ) := zero_lt_one.trans_le hd
  have hu := he.trans ((one_div_le_one_div_of_le zero_lt_one
    (one_le_rpow hd hδ.le)).trans_eq one_div_one)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hd₀, mul_comm] at hu
    exact hx.not_ge hu
  refine ⟨ha, ?_⟩
  have hh : |(a:ℝ)| ≤ (D:ℝ)^(δ/2) * D := by
    have hb := abs_sub ((D:ℝ)*x) (D*x-a)
    rw [sub_sub_cancel, abs_mul, abs_of_pos hd₀] at hb
    linarith only [hu, hb, hd, mul_le_mul_of_nonneg_right hc hd₀.le]
  rw [sub_div' hd₀.ne', mul_comm x, abs_div, abs_of_pos hd₀]
  refine (mul_le_mul (div_le_div_of_nonneg_right he hd₀.le)
    ((outside_bound _ ha).trans hh) (by positivity) (by positivity)).trans_eq ?_
  rw [show (D:ℝ)^δ = (D:ℝ)^(δ/2) * (D:ℝ)^(δ/2) by
    rw [← rpow_add hd₀, add_halves]]
  field_simp

theorem mixedReturnLaw_proof : mixedReturnLaw := by
  intro x hx
  rintro ⟨δ,hδ,hf⟩
  let A (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let B (i : ℕ) : ℚ := if i = 0 then 0 else 1
  refine ⟨{2,3},by simp [Nat.prime_two, Nat.prime_three],{0,1,2},A,B,δ/2,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := (tendsto_rpow_atTop (half_pos hδ)).comp ht
  refine (hf.and_eventually ((ht.eventually_ge_atTop 1).and
    (((ht.const_mul_atTop (abs_pos.mpr hx)).eventually_gt_atTop 1).and
      (hu.eventually_ge_atTop (|x|+1))))).mono ?_
  rintro D ⟨⟨n,m,hn,hm,hD,a,he⟩,hd,hx',hc⟩
  obtain ⟨ha,hb⟩ := return_numerator hδ hd hx' hc he
  have hs : ∃ u v : ℤ, u.natAbs = 2^n ∧ v.natAbs = 3^m ∧ u + v = D := by
    rw [hD, Int.natCast_natAbs]
    rcases le_total ((3:ℤ)^m) (2^n) with h | h
    · exact ⟨2^n,-3^m,by simp,by simp,by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring⟩
    · exact ⟨-2^n,3^m,by simp,by simp,by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring⟩
  obtain ⟨u,v,hu',hv',hs⟩ := hs
  have hu₀ : u ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hu']; positivity)
  have hv₀ : v ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hv']; positivity)
  have hu₁ : outside {2,3} u = 1 := by
    simp [outside, hu', Nat.primeFactors_pow 2 hn.ne', Nat.prime_two]
  have hv₁ : outside {2,3} v = 1 := by
    simp [outside, hv', Nat.primeFactors_pow 3 hm.ne', Nat.prime_three]
  let y (j : ℕ) := if j = 0 then a else if j = 1 then u else v
  refine ⟨y,a,by simp [y,ha,hu₀,hv₀],by simp [form,y,A],?_,?_⟩
  · simpa [form,y,B] using congrArg (fun z : ℤ ↦ (z:ℝ)) hs
  · simpa [y,hu₁,hv₁] using hb

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedReturnLaw_proof
