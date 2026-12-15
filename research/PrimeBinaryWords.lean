/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryCost

/-! # A common multiplicity threshold from the two discrepancy estimates -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

private theorem lengths :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ n → (k:ℝ) ≤ (log n)^(2:ℝ) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (1/log 2)] with n hn k hk
  have ht := log_le_log (by positivity) hk
  rw [log_pow] at ht
  rw [Real.rpow_two,sq]
  apply le_of_mul_le_mul_right _ hl
  refine ht.trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right ((by positivity : 0 ≤ 1/log 2).trans hn)
    ((div_le_iff₀ hl).mp hn)

private theorem ceil_gain {k m : ℕ} (hk : 0 < k)
    (h : ∀ t : ℕ, t^2+1 < 2*k → ¬ m ≤ k+t) : k + ⌈sqrt (2*k-1:ℝ)⌉₊ ≤ m := by
  have hm := h 0 (by norm_num; omega)
  have hx : 2*k ≤ (m-k)^2+1 := by
    by_contra! hl
    exact h (m-k) hl (by omega)
  have hz : 2*(k:ℝ) ≤ ((m-k:ℕ):ℝ)^2+1 := by exact_mod_cast hx
  have hs : ⌈sqrt (2*k-1:ℝ)⌉₊ ≤ m-k :=
    Nat.ceil_le.mpr (sqrt_le_iff.mpr ⟨by positivity, by linarith⟩)
  omega

theorem wordLaw_of_inputs {z : ℕ → Fin 2} (hl : leadLaw z) (hb : budgetLaw z) : wordLaw z := by
  obtain ⟨K,c,hK,hc,he⟩ := hl
  have hK₀ := zero_lt_one.trans_le hK
  let T (n : ℕ) := exp (c/2 * sqrt (log n))
  have hu (A : ℝ) (hA : 0 ≤ A) : ∀ᶠ n : ℕ in atTop,
      ∀ k t : ℕ, t^2+1 < 2*k → (k:ℝ) ≤ (log n)^A →
        ∀ S : Finset (Block k), S.card ≤ k+t →
          T n ≤ ((omitted z n k S).card:ℝ) ∧
            ((2:ℝ)^k ≤ n / (T n)^2 → frequent z n k (T n) ≠ S) := by
    obtain ⟨b,B,hb',_,hs⟩ := hb A hA
    filter_upwards [he, hs, scale A B K b (c/2) hK₀ hb' (by positivity),
      eventually_gt_atTop 0] with n he' hw hv hn k t ht hL S hS
    have hk : 0 < k := by omega
    have hT : 1 ≤ T n := Real.one_le_exp_iff.mpr (by positivity)
    have hp := zero_lt_one.trans_le hT
    have he'' : ∀ i ≤ 3*n, |lead z i| ≤ K*n/(T n)^2 := by
      dsimp [T]
      rw [← exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
      rw [show -(((2:ℕ):ℝ) * (c/2 * sqrt (log n))) = -c*sqrt (log n) by push_cast; ring]
      exact he'
    have he₁ : 1 ≤ K*n/(T n)^2 := by
      have hh : |lead z 1| = 1 := by
        rw [lead,sum_range_one,sign]
        split <;> norm_num
      exact hh.symm.le.trans (he'' 1 (by omega))
    have hL₀ : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    have exit := many_exits hn ht hS hT he₁ (by positivity : 0 ≤ (log n)^B)
      he'' (hw k hk hL) (hv k hL)
    constructor
    · by_contra! h
      have h₂ : T n ≤ K*n/T n := by
        rw [le_div_iff₀ hp,← sq]
        simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (T n)^2)).mp he₁
      have hx : ((exits z n k S).card:ℝ) ≤ ((omitted z n k S).card:ℝ) :=
        Nat.cast_le.mpr (card_filter_le _ _)
      have h₄ : (1:ℝ) ≤ 4*k := by exact_mod_cast (show 1 ≤ 4*k by omega)
      exact (exit (h.le.trans h₂)).not_ge
        (hx.trans (h.le.trans (le_mul_of_one_le_left hp.le h₄)))
    · rintro h₂ rfl
      have htk : t ≤ k := by by_contra! h; nlinarith
      obtain ⟨hx,hy⟩ := rare_bounds hk hp.le (z := z) (n := n) (by omega)
      apply (exit _).not_ge hy
      refine hx.trans ((mul_le_mul_of_nonneg_right h₂ hp.le).trans ?_)
      rw [show (n:ℝ)/(T n)^2*T n = n/T n by field_simp]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hK) hp.le
  refine ⟨c/2,by positivity,?_,?_⟩
  · intro A hA
    filter_upwards [hu A hA] with n hn k t ht hk S hs using (hn k t ht hk S hs).1
  filter_upwards [hu 2 (by norm_num),lengths] with n hn hlen k hk h
  have hT : 1 ≤ T n := Real.one_le_exp_iff.mpr (by positivity)
  have hk' := hlen k (h.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hT)))
  refine ceil_gain hk fun t ht hs ↦ ?_
  exact (hn k t ht hk' _ hs).2 h rfl

theorem transferLaw_proof : transferLaw := fun _ ↦ wordLaw_of_inputs

#print leadLaw
#print budgetLaw
#print wordLaw
#print transferLaw

end RokickiConstant.MarkedMoments.Lag.Binary

#print axioms RokickiConstant.MarkedMoments.Lag.Binary.rare_bounds
#print axioms RokickiConstant.MarkedMoments.Lag.Binary.no_cross
#print axioms RokickiConstant.MarkedMoments.Lag.Binary.visit_budget
#print axioms RokickiConstant.MarkedMoments.Lag.Binary.many_exits
#print axioms RokickiConstant.MarkedMoments.Lag.Binary.transferLaw_proof
