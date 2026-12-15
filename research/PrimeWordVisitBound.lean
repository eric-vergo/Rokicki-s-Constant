/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordVisitCost
import research.PrimeWordBoundary

/-! # First-visit bounds against the square-root logarithmic discrepancy -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private theorem total {n k : ℕ} {S : Finset (Fin k → Fin 2)} {E T : ℝ}
    (hk : 0 < k) (hs : S.card ≤ 2*k) (he : 1 ≤ E) (ht : 1 ≤ T)
    (hu : ∀ i ≤ 3*n, |Switch.lead i| ≤ E)
    (hb : ((bad n k S).card:ℝ) ≤ E*T+1)
    (hc : ((boundary (bad n k S)).card:ℝ) ≤ 8*k*T+2) :
    ((visits n k S).card:ℝ) ≤ 112*k^2*(E*T) := by
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 1 ≤ (k:ℝ)*T := one_le_mul_of_one_le_of_one_le hK ht
  have h₂ : 1 ≤ E*T := one_le_mul_of_one_le_of_one_le he ht
  have h₃ : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have h₄ : (k:ℝ) ≤ k^2*(E*T) := h₃.trans (le_mul_of_one_le_right (sq_nonneg _) h₂)
  have h₅ : E*T ≤ (k:ℝ)^2*(E*T) :=
    le_mul_of_one_le_left (zero_le_one.trans h₂) (hK.trans h₃)
  have hx : ((bad n k S).card:ℝ) + k ≤ 3*k^2*(E*T) := by linarith
  have hy : ((boundary (bad n k S)).card:ℝ)+1 ≤ 11*k*T := by linarith
  have hz : 2*(⌊E⌋₊:ℝ)+1 ≤ 3*E := by linarith [Nat.floor_le (zero_le_one.trans he)]
  have hs' : (S.card:ℝ) ≤ 2*k := by exact_mod_cast hs
  refine (Nat.cast_le.mpr (visits_card (S := S) hk hu)).trans ?_
  push_cast
  have h₀ : 0 ≤ T := zero_le_one.trans ht
  have he₀ : 0 ≤ E := zero_le_one.trans he
  refine le_trans (add_le_add hx (mul_le_mul hy
    (mul_le_mul hs' hz (by positivity) (by positivity)) (by positivity) (by positivity))) ?_
  linarith only [show 0 ≤ (k:ℝ)^2*(E*T) by positivity]

theorem marked_return {n k : ℕ} {S : Finset (Fin k → Fin 2)} {K T b : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hs : S.card ≤ 2*k) (ht : 1 ≤ T)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2)
    (hu : ∀ f, budget n k 0 f → b*n ≤ (k:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i)
    (hc : 56*(2*K)*(k:ℝ)^4 < b*T)
    (hb : ((bad n k S).card:ℝ) ≤ K*n/T+1)
    (hd : ((boundary (bad n k S)).card:ℝ) ≤ 8*k*T+2) : oppositeIn n k S := by
  by_contra h
  have hT := zero_lt_one.trans_le ht
  have hE : 1 ≤ K*n/T^2 := by
    have h₁ : |Switch.lead 1| = 1 := by
      rw [Switch.lead,sum_range_one,raceSign]
      split <;> norm_num
    exact h₁.symm.le.trans (he 1 (by omega))
  have het : K*n/T^2*T = K*n/T := by field_simp
  have hm := total hk hs hE ht he (by rw [het]; exact hb) hd
  obtain ⟨f,hf,hf'⟩ := visit_budget h hs
  have hle := (hu f hf).trans (mul_le_mul_of_nonneg_left (hf'.trans hm) (sq_nonneg _))
  rw [het] at hle
  have hx : b*(n:ℝ) ≤ 56*(2*K)*k^4*n/T := by
    refine hle.trans (le_of_eq ?_)
    ring
  linarith only [(le_div_iff₀ hT).mp hx,mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn)]

end RokickiConstant.MarkedMoments.Lag.Words
