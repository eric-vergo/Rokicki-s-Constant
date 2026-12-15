/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSumTargets
import research.PrimeLagBandWeight

/-! # Cost of all labels visible on the given primes -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m k y p : ℕ} {S : Finset ℕ} {K : ℝ}

noncomputable def charged (K : ℝ) (S : Finset ℕ) (p : ℕ) (e : Label m) : ℝ :=
  if e.isSome then if p ∈ S then K / p else 0 else 1

theorem charged_nonneg (hK : 0 < K) (S : Finset ℕ) (p : ℕ) (e : Label m) :
    0 ≤ charged K S p e := by
  unfold charged
  split
  · split <;> positivity
  exact zero_le_one

private theorem sum_charge (hK : 0 < K) (hk : 32*K ≤ k) (hm : m ≤ 4) (hp : p.Prime) :
    ∑ e : Label m, charged K S p e ≤ if p ∈ S then ((p:ℝ)/(p-1))^k else 1 := by
  have hx : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hd : 0 < (p:ℝ)-1 := by linarith
  have h₁ : Fintype.card (Bool × Finset (Fin m)) ≤ 32 := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_finset,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hm)).trans
      (by decide)
  rw [Fintype.sum_option]
  by_cases h : p ∈ S
  · simp only [charged,h,if_true,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,
      if_false,sum_const,nsmul_eq_mul,card_univ]
    have hu : (Fintype.card (Bool × Finset (Fin m)) : ℝ) * (K/p) ≤ (k:ℝ)*(1/(p-1:ℝ)) := by
      rw [← mul_div_assoc,← mul_div_assoc,mul_one]
      exact div_le_div₀ (Nat.cast_nonneg _) ((mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) hK.le).trans hk)
        hd (sub_le_self _ zero_le_one)
    have he : (p:ℝ)/(p-1) = 1+1/(p-1) := by field_simp; ring
    rw [he]
    exact le_trans (by linarith only [hu]) (one_add_mul_le_pow
      (by linarith only [show 0 ≤ 1/((p:ℝ)-1) by positivity]) k)
  simp [charged,h]

theorem all_charges (hK : 0 < K) (hk : 32*K ≤ k) (hm : m ≤ 4) (hS : S ⊆ allPrimes y) :
    ∑ e : ↥(allPrimes y) → Label m, ∏ p, charged K S p.val (e p) ≤
      (∏ p ∈ S, (p:ℝ)/(p-1))^k := by
  rw [← Fintype.prod_sum (fun p : ↥(allPrimes y) ↦ charged (m := m) K S p.val)]
  refine le_trans (b := ∏ p : ↥(allPrimes y),
    if p.val ∈ S then ((p.val:ℝ)/(p.val-1))^k else 1) ?_ ?_
  · exact Finset.prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ charged_nonneg hK _ _ _)
      (fun p _ ↦ sum_charge (S := S) hK hk hm (all_prime _ p.property))
  rw [prod_coe_sort (allPrimes y) (fun p ↦ if p ∈ S then ((p:ℝ)/(p-1))^k else 1),
    ← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hS,prod_pow]

end RokickiConstant.MarkedMoments.Lag.Band
