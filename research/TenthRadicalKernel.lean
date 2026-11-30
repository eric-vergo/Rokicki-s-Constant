/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TenthRadicals

/-! # Exact kernel of the tenth-power classes of rational primes -/

open Finset
namespace RokickiConstant.TenthNonresidue

local notation "K" => CyclotomicField 10 ℚ

/-- The real quadratic subfield of the tenth cyclotomic field contains a square root of five. -/
theorem exists_sq_eq_five : ∃ y : K, y ^ 2 = 5 := by
  let : Algebra ℚ K := CyclotomicField.algebra 10 ℚ
  let z := IsCyclotomicExtension.zeta 10 ℚ K
  let w := z ^ 2
  have hw : IsPrimitiveRoot w 5 :=
    (IsCyclotomicExtension.zeta_spec 10 ℚ K).pow (by decide) (by decide : 10 = 2 * 5)
  have hsum := hw.geom_sum_eq_zero (by decide : 1 < 5)
  norm_num [Finset.sum_range_succ] at hsum
  refine ⟨1 + 2 * w ^ 2 + 2 * w ^ 3, ?_⟩
  linear_combination (4 * w ^ 2 + 4 * w - 4) * hsum

/-- A product of distinct rational primes is a tenth power in the cyclotomic
field exactly when the exponent at five is divisible by five and every other
exponent is divisible by ten. This includes the prime two. -/
theorem exists_tenth_root_iff {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (e : ι → ℕ) :
    (∃ z : K, z ^ 10 = ∏ i, (p i : K) ^ e i) ↔
      ∀ i, (if p i = 5 then 5 else 10) ∣ e i := by
  classical
  constructor
  · rintro ⟨z, hz⟩ i
    split
    · exact five_dvd_exponent p hp hi e hz i
    · exact ten_dvd_exponent p hp hi e hz i (by assumption)
  · intro h
    obtain ⟨y, hy⟩ := exists_sq_eq_five
    have hr (i : ι) : ∃ a : K, a ^ 10 = (p i : K) ^ e i := by
      have hd := h i
      by_cases h5 : p i = 5
      · simp only [h5, if_true] at hd
        obtain ⟨v, hv⟩ := hd
        refine ⟨y ^ v, ?_⟩
        rw [hv, h5]
        push_cast
        calc
          _ = (y ^ 2) ^ (5 * v) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
          _ = _ := by rw [hy]
      · simp only [h5, if_false] at hd
        obtain ⟨v, hv⟩ := hd
        exact ⟨(p i : K) ^ v, by rw [hv, ← pow_mul, Nat.mul_comm]⟩
    choose a ha using hr
    exact ⟨∏ i, a i, by rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ ↦ ha i⟩

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.exists_tenth_root_iff
