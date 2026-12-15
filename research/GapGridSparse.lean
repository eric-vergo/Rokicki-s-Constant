/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridQuietTargets

/-! # Arbitrarily long unchanged runs from sublinear shell edits -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

theorem quiet_of_thin {x : ℕ → ℕ} (h : thin x) : quiet x := by
  intro L N
  by_contra! hf
  have hε : 0 < 1/(2*((L:ℝ)+1)) := by positivity
  obtain ⟨n,hn,hn'⟩ := ((h _ hε).and_eventually (eventually_gt_atTop (2*L+N))).exists
  let E := (Ico n (2*n)).filter fun i ↦ x i ≠ primes i
  let S := (range L ×ˢ E).image fun p ↦ p.2-p.1
  have hs : Ico n (2*n-L) ⊆ S := by
    intro j hj
    obtain ⟨hj,hk⟩ := mem_Ico.mp hj
    obtain ⟨i,hij,hil,hi⟩ := hf j (by omega)
    refine mem_image.mpr ⟨(i-j,i),mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Ico.mpr (by omega),hi⟩⟩,?_⟩
    dsimp
    omega
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Ico,card_product,card_range] at hc
  have he : (n:ℝ) < 2*L*(edits x primes n:ℝ) := by
    change (n:ℝ) < 2*L*(E.card:ℝ)
    exact_mod_cast (show n < 2*L*E.card by rw [mul_assoc]; omega)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hn
  nlinarith [Nat.cast_nonneg (α := ℝ) (edits x primes n)]

theorem thin_of_rate {x : ℕ → ℕ} {C : ℝ} (h : ∀ᶠ n : ℕ in atTop,
    (edits x primes n:ℝ)*log (log n) ≤ C*n) : thin x := by
  intro ε hε
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Eventually.frequently
  filter_upwards [h,ht.eventually_ge_atTop (C/ε),ht.eventually_gt_atTop 0]
    with n hn hu hp
  change C/ε ≤ log (log n) at hu
  rw [div_le_iff₀ hε] at hu
  apply le_of_mul_le_mul_right _ hp
  exact hn.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by
    simp only [Function.comp_apply]; ring))

end MovingMod

end RokickiConstant.GapModel
