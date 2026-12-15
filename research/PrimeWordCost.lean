/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordBoundary

/-! # A finite alternative between many omitted words and many rare boundaries -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private theorem cost_bound {B : Finset ℕ} {q k : ℕ} {E T : ℝ}
    (he : 1 ≤ E) (ht : 1 ≤ T) (hk : 1 ≤ (k:ℝ)) (hq : (q:ℝ) ≤ 2*E+1)
    (hb : (B.card:ℝ) ≤ E*T+1) (hc : ((boundary B).card:ℝ) ≤ 4*k*T+2) :
    ((marked B ((q+1)*k)).card:ℝ) ≤ 56*k^2*(E*T) := by
  have h₁ : 1 ≤ E*k := one_le_mul_of_one_le_of_one_le he hk
  have h₂ : 1 ≤ (k:ℝ)*T := one_le_mul_of_one_le_of_one_le hk ht
  have h₃ : 1 ≤ E*T := one_le_mul_of_one_le_of_one_le he ht
  have hh : 2*((q:ℝ)+1)*k+1 ≤ 9*E*k := by
    have hm : (q:ℝ)+1 ≤ 4*E := by linarith
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k)]
  have hb' : (B.card:ℝ) ≤ 2*k^2*(E*T) := by
    have hm : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hk
    linarith [mul_le_mul_of_nonneg_right hm (zero_le_one.trans h₃)]
  refine (Nat.cast_le.mpr (card_marked B ((q+1)*k))).trans ?_
  push_cast
  rw [← mul_assoc (2:ℝ)]
  have hm : ((boundary B).card:ℝ) ≤ 6*k*T := by linarith
  have hn := mul_le_mul hm hh (by positivity) ((Nat.cast_nonneg _).trans hm)
  linarith only [hb',hn]

theorem dichotomy_of_marked {n k p : ℕ} {S : Finset (Fin k → Fin 2)} {K T b : ℝ}
    (hn : 0 < n) (hp : 0 < p) (ht : 1 ≤ T)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2)
    (hu : ∀ q : ℕ, 2*(K*n/T^2) < q →
      b*n ≤ (p:ℝ)^2 * ((marked (bad n k S) ((q+1)*p)).card:ℝ))
    (hc : 56*K*(p:ℝ)^4 < b*T) :
    K*n/T+1 < ((bad n k S).card:ℝ) ∨
      4*p*T+2 < ((boundary (bad n k S)).card:ℝ) := by
  let E := K*n/T^2
  have hT := zero_lt_one.trans_le ht
  have hE : 1 ≤ E := by
    have h₁ : |Switch.lead 1| = 1 := by
      rw [Switch.lead,sum_range_one,raceSign]
      split <;> norm_num
    exact h₁.symm.le.trans (he 1 (by omega))
  let q := ⌊2*E⌋₊+1
  have hq : 2*E < (q:ℝ) := by simpa [q] using Nat.lt_floor_add_one (2*E)
  have hq' : (q:ℝ) ≤ 2*E+1 := by
    unfold q
    push_cast
    exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ 2*E)) _
  have het : E*T = K*n/T := by unfold E; field_simp
  by_contra! h
  have hm := cost_bound hE ht (by exact_mod_cast hp : 1 ≤ (p:ℝ)) hq'
    (B := bad n k S) (by rw [het]; exact h.1) h.2
  have hle := (hu q hq).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [het] at hle
  have hx : b*(n:ℝ) ≤ 56*K*p^4*n/T := by
    refine hle.trans (le_of_eq ?_)
    ring
  linarith only [(le_div_iff₀ hT).mp hx,mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn)]

theorem dichotomy {n k : ℕ} {S : Finset (Fin k → Fin 2)} {K T b : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hs : S.card ≤ k) (ht : 1 ≤ T)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2)
    (hu : ∀ f, budget n k 0 f → b*n ≤ (k:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i)
    (hc : 56*K*(k:ℝ)^4 < b*T) :
    K*n/T+1 < ((bad n k S).card:ℝ) ∨
      4*k*T+2 < ((boundary (bad n k S)).card:ℝ) := by
  refine dichotomy_of_marked hn hk ht he (fun q hq ↦ ?_) hc
  obtain ⟨f,hf,hf'⟩ := word_budget hk hs hq he
  exact (hu f hf).trans (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))

end RokickiConstant.MarkedMoments.Lag.Words
