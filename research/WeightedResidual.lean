/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WeightedResidualTargets
import research.MixedPower

/-! # Scaling and two-coordinate reduction for the weighted residual -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

private theorem split_two (n : ℕ) :
    (2 : ℝ) ^ (n.factorization 2) * ((ordCompl[2] n : ℕ) : ℝ) = n := by
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n 2 :
    (2 : ℕ) ^ (n.factorization 2) * ordCompl[2] n = n)

theorem weightedScaleLaw_proof : weightedScaleLaw := by
  intro x g D a hg ha
  unfold weightedResidual
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hg.ne'
    (Int.natAbs_ne_zero.mpr ha), Finsupp.add_apply, pow_add, Nat.ordCompl_mul]
  push_cast
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
  field_simp
  linear_combination - |(D:ℝ) * x - a| * ((ordCompl[2] g : ℕ) : ℝ) * ((ordCompl[2] D : ℕ) : ℝ) *
    split_two g

private theorem outside_two (a : ℤ) (ha : a ≠ 0) : outside {2} a = ordCompl[2] a.natAbs := by
  have h := Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr ha)
  unfold outside
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [← Nat.support_factorization (ordCompl[2] a.natAbs), Nat.factorization_ordCompl,
    Finsupp.support_erase, Nat.support_factorization, sdiff_singleton_eq_erase]
  exact prod_congr rfl fun p hp ↦ by rw [Finsupp.erase_ne (mem_erase.mp hp).1]

private theorem mixed_weight (x : ℝ) {D : ℕ} {a : ℤ} (hd : 0 < D)
    (ha : 1 ≤ a) (hu : a ≤ D) :
    |x - a / (D : ℝ)| * ((outside {2} a : ℝ) * outside {2} D) ≤ weightedResidual x D a := by
  have hd' : 0 < (D : ℝ) := by positivity
  have hn : (D : ℤ) ≠ 0 := by omega
  have hab : (a.natAbs : ℝ) ≤ D := by exact_mod_cast (show a.natAbs ≤ D by omega)
  rw [outside_two _ (show a ≠ 0 by omega), outside_two _ hn, Int.natAbs_natCast,
    weightedResidual, sub_div' hd'.ne', mul_comm x, abs_div, abs_of_pos hd']
  rw [← split_two a.natAbs] at hab
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hab
    (show 0 ≤ |(D:ℝ) * x - a| * ((ordCompl[2] D : ℕ) : ℝ) by positivity)]

theorem weightedLower_of_subspace (h : oneFormSubspace) : weightedLowerLaw := by
  intro x hx halg η hη
  by_contra! hf
  apply transcendental_of_mixedApproximation hx h _ halg
  let A (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let B (i : ℕ) : ℚ := if i = 0 then 0 else 1
  refine ⟨{2},by simp [Nat.prime_two],{0,1},A,B,η,hη,?_⟩
  refine (hf.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro D ⟨⟨a,ha,hu,he⟩,hd⟩
  let y (i : ℕ) : ℤ := if i = 0 then a else D
  have h₁ : a ≠ 0 := by omega
  refine ⟨y,a,by simp [y,h₁,hd.ne'],by simp [form,y,A],by simp [form,y,B],?_⟩
  simpa [y] using (mixed_weight x hd ha hu).trans he

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.weightedScaleLaw_proof
#print axioms RokickiConstant.MixedPower.weightedLower_of_subspace
