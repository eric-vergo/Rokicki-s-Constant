/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePairBandTargets

/-! # Cost of removing the prime factors of an arbitrary shift -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

theorem one_le_pairLoss {h : ℕ} (hh : 0 < h) : 1 ≤ pairLoss h := by
  have hs := single_le_sum (s := h.divisors) (f := fun d : ℕ ↦ 1 / √(d:ℝ))
    (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hh.ne')
  simpa [pairLoss] using hs

private theorem omega_sqrt {m : ℕ} (hm : Squarefree m) (hc : m.Coprime (Nat.factorial 8)) :
    (2:ℝ)^m.primeFactors.card ≤ √(m:ℝ) := by
  apply le_sqrt_of_sq_le
  rw [← pow_mul, mul_comm, pow_mul, ← prod_const]
  have hprod : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  nth_rw 1 [hprod]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have h : 8 < p := by
    by_contra! h
    exact hprime.not_dvd_one ((Nat.coprime_iff_isRelPrime.mp hc
      (Nat.mem_primeFactors.mp hp).2.1 (Nat.dvd_factorial hprime.pos h)).dvd)
  exact_mod_cast (show 2^2 ≤ p by omega)

private theorem split_mass {m e d : ℕ} (h : d = m*e) (hm : Squarefree m)
    (hc : m.Coprime (Nat.factorial 8)) (he : 0 < e) :
    (2:ℝ)^d.primeFactors.card / d ≤
      (1 / √(m:ℝ)) * ((2:ℝ)^e.primeFactors.card / e) := by
  have hp : 0 < m := hm.ne_zero.bot_lt
  rw [h, Nat.primeFactors_mul hp.ne' he.ne', Nat.cast_mul]
  have hω := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (card_union_le m.primeFactors e.primeFactors)
  rw [pow_add] at hω
  refine (div_le_div_of_nonneg_right
    (hω.trans (mul_le_mul_of_nonneg_right (omega_sqrt hm hc) (by positivity)))
      (by positivity)).trans_eq ?_
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))]

/-- Split every squarefree d at gcd(d,h). The second part is coprime to h. -/
theorem roughDenominator_shift {h : ℕ} (hh : 0 < h) (Z : ℕ) :
    roughDenominator 2 (Nat.factorial 8) Z ≤
      pairLoss h * roughDenominator 2 (Nat.factorial 8 * h) Z := by
  classical
  let M := Nat.factorial 8
  let S := (harmonicSupport M Z).filter Squarefree
  let T := (harmonicSupport (M*h) Z).filter Squarefree
  let f (d : ℕ) := (d.gcd h, d / d.gcd h)
  let w (z : ℕ × ℕ) := 1 / √(z.1:ℝ) * ((2:ℝ)^z.2.primeFactors.card / z.2)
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
      exact split_mass (hmul d) (hd'.squarefree_of_dvd hm)
        ((mem_filter.mp hd).2.of_dvd_left hm) (hd'.squarefree_of_dvd he).ne_zero.bot_lt
    _ = ∑ z ∈ S.image f, w z := (sum_image hi).symm
    _ ≤ ∑ z ∈ h.divisors ×ˢ T, w z :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by unfold w; positivity)
    _ = _ := by
      rw [sum_product, pairLoss, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [roughDenominator, mul_sum]
      rfl

end RokickiConstant.PrimeTupleSelberg
