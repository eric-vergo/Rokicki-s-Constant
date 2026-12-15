/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordCost

/-! # Pass from boundary and omission costs to per-word multiplicities -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem count_of_dichotomy {n k m p : ℕ} {K T : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hmp : m ≤ p) (hp : 0 < p) (hK : 1 ≤ K) (ht : 1 ≤ T)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2)
    (hd : ∀ S : Finset (Fin k → Fin 2), S.card ≤ m →
      K*n/T+1 < ((bad n k S).card:ℝ) ∨
      4*p*T+2 < ((boundary (bad n k S)).card:ℝ)) :
    (∀ S : Finset (Fin k → Fin 2), S.card ≤ m → T ≤ (misses n k S : ℝ)) ∧
    ((2:ℝ)^k ≤ n/T^2 → m+1 ≤ (frequent n k T).card) := by
  have hT := zero_lt_one.trans_le ht
  have h₁ : 1 ≤ K*n/T^2 := by
    have h : |Switch.lead 1| = 1 := by
      rw [Switch.lead,sum_range_one,raceSign]
      split <;> norm_num
    exact h.symm.le.trans (he 1 (by omega))
  have h₂ : T ≤ K*n/T := by
    rw [le_div_iff₀ hT,← sq]
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < T^2)).mp h₁
  constructor
  · intro S hs
    have hb : (bad n k S).card ≤ misses n k S + 1 := card_insert_le _ _
    have h₃ : ((bad n k S).card:ℝ) ≤ (misses n k S:ℝ) + 1 := by exact_mod_cast hb
    rcases hd _ hs with h|h
    · linarith
    have h₄ : ((boundary (bad n k S)).card:ℝ) ≤ ((bad n k S).card:ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    have h₅ : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith [mul_le_mul_of_nonneg_right h₅ hT.le]
  · intro h₂k
    by_contra! h
    have hs := Nat.le_of_lt_succ h
    obtain ⟨hx,hy⟩ := rare_bounds_of_card n k hk T hT.le (hs.trans hmp)
    refine (hd _ hs).elim (fun h' ↦ h'.not_ge (hx.trans ?_)) hy.not_gt
    refine add_le_add_left ((mul_le_mul_of_nonneg_right h₂k hT.le).trans ?_) _
    rw [show n/T^2*T = (n:ℝ)/T by field_simp]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hK) hT.le

theorem count {n k : ℕ} {K T b : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hK : 1 ≤ K) (ht : 1 ≤ T)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2)
    (hu : ∀ f, budget n k 0 f → b*n ≤ (k:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i)
    (hc : 56*K*(k:ℝ)^4 < b*T) :
    (∀ S : Finset (Fin k → Fin 2), S.card ≤ k → T ≤ (misses n k S : ℝ)) ∧
    ((2:ℝ)^k ≤ n/T^2 → k+1 ≤ (frequent n k T).card) := by
  exact count_of_dichotomy hn hk le_rfl hk hK ht he
    (fun _ hs ↦ dichotomy hn hk hs ht he hu hc)

end RokickiConstant.MarkedMoments.Lag.Words
