/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTripleTargets

/-! # Cost of removing the prime factors of one difference from a fixed-dimensional sieve -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

theorem one_le_tripleLoss {h : ℕ} (hh : 0 < h) : 1 ≤ tripleLoss h := by
  have hs := single_le_sum (s := h.divisors) (f := fun d : ℕ ↦ 1 / (d:ℝ)^(3/4:ℝ))
    (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hh.ne')
  simpa [tripleLoss] using hs

private theorem omega_quarter {r m : ℕ} (hm : Squarefree m) (hc : m.Coprime (Nat.factorial (r^4))) :
    (r:ℝ)^m.primeFactors.card ≤ (m:ℝ)^(1/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_natCast ((m:ℝ)^(1/4:ℝ)) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (1/4:ℝ)*(4:ℕ)=1 by norm_num, Real.rpow_one]
  rw [← pow_mul, mul_comm, pow_mul, ← prod_const]
  have hprod : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  nth_rw 1 [hprod]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have h : r^4 < p := by
    by_contra! h
    exact hprime.not_dvd_one ((Nat.coprime_iff_isRelPrime.mp hc
      (Nat.mem_primeFactors.mp hp).2.1 (Nat.dvd_factorial hprime.pos h)).dvd)
  exact_mod_cast (show r^4 ≤ p by omega)

private theorem split_mass {r m e d : ℕ} (hr : 0 < r) (h : d = m*e) (hm : Squarefree m)
    (hc : m.Coprime (Nat.factorial (r^4))) (he : 0 < e) :
    (r:ℝ)^d.primeFactors.card / d ≤
      (1 / (m:ℝ)^(3/4:ℝ)) * ((r:ℝ)^e.primeFactors.card / e) := by
  have hp : 0 < m := hm.ne_zero.bot_lt
  rw [h, Nat.primeFactors_mul hp.ne' he.ne', Nat.cast_mul]
  have hω := pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (card_union_le m.primeFactors e.primeFactors)
  rw [pow_add] at hω
  refine (div_le_div_of_nonneg_right
    (hω.trans (mul_le_mul_of_nonneg_right (omega_quarter hm hc) (by positivity)))
      (by positivity)).trans_eq ?_
  have hid : (m:ℝ)^(1/4:ℝ)*(m:ℝ)^(3/4:ℝ) = m := by
    rw [← Real.rpow_add (by positivity : 0 < (m:ℝ))]
    norm_num
  field_simp
  linear_combination hid

/-- Split every squarefree d at gcd(d,h). The second part is coprime to h. -/
theorem dimension_shift {r M h : ℕ} (hr : 0 < r) (hM : Nat.factorial (r^4) ∣ M) (hh : 0 < h) (Z : ℕ) :
    roughDenominator r M Z ≤
      tripleLoss h * roughDenominator r (M * h) Z := by
  classical
  let S := (harmonicSupport M Z).filter Squarefree
  let T := (harmonicSupport (M*h) Z).filter Squarefree
  let f (d : ℕ) := (d.gcd h, d / d.gcd h)
  let w (z : ℕ × ℕ) := 1 / (z.1:ℝ)^(3/4:ℝ) * ((r:ℝ)^z.2.primeFactors.card / z.2)
  have hmul (d : ℕ) : d = (f d).1 * (f d).2 :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)).symm
  have hi : Set.InjOn f S := by
    intro x _ y _ he
    exact (hmul x).trans (he ▸ (hmul y).symm)
  have hs : S.image f ⊆ h.divisors ×ˢ T := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨hZ,hc⟩ := mem_filter.mp hd
    have hd₁ := (mem_Icc.mp hZ).1
    have he : (f d).2 ∣ d := dvd_of_mul_left_eq _ (hmul d).symm
    have ht := hd'.squarefree_of_dvd he
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hh.ne'⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.ne_zero.bot_lt,
        (Nat.le_of_dvd hd₁ he).trans (mem_Icc.mp hZ).2⟩,
        (hc.of_dvd_left he).mul_right (Nat.coprime_div_gcd_of_squarefree hd')⟩,ht⟩⟩
  calc
    _ ≤ ∑ d ∈ S, w (f d) := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      have hm := Nat.gcd_dvd_left d h
      have he : (f d).2 ∣ d := dvd_of_mul_left_eq _ (hmul d).symm
      exact split_mass hr (hmul d) (hd'.squarefree_of_dvd hm)
        (((mem_filter.mp hd).2.of_dvd_left hm).of_dvd_right hM) (hd'.squarefree_of_dvd he).ne_zero.bot_lt
    _ = ∑ z ∈ S.image f, w z := (sum_image hi).symm
    _ ≤ ∑ z ∈ h.divisors ×ˢ T, w z :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by unfold w; positivity)
    _ = _ := by
      rw [sum_product, tripleLoss, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [roughDenominator, mul_sum]

theorem triple_shift {M h : ℕ} (hM : Nat.factorial 81 ∣ M) (hh : 0 < h) (Z : ℕ) :
    roughDenominator 3 M Z ≤
      tripleLoss h * roughDenominator 3 (M * h) Z :=
  dimension_shift (by decide : 0 < 3) hM hh Z

end RokickiConstant.PrimeTupleSelberg
