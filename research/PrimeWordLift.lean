/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtend
import research.PrimeWordSeed

/-! # Lift a short list two digits farther without losing the shell bound -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem lift_list {n k L : ℕ} {S : Finset (Fin k → Fin 2)} (hk : 3 ≤ k)
    (hl : k ≤ L) (hc : S.card ≤ k+2)
    (h₃ : 6 ≤ ((good n k S).image (primeBlock 3)).card) :
    ∃ R : Finset (Fin (k+2) → Fin 2), R.card ≤ k+2 ∧
      marked (bad n (k+2) R) L ⊆ marked (bad n k S) (2*L) := by
  let J := (starts n (k+2)).filter fun i ↦ ∀ t ≤ k, i+t ∈ good n k S
  let R := J.image (primeBlock (k+2))
  have hs : (good n k S).image (primeBlock k) ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hi).2
  refine ⟨R,extension_card hk ((card_le_card hs).trans hc) h₃
    (fun i hi ↦ (mem_filter.mp hi).2),?_⟩
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
  rw [mem_Icc] at hi'
  rcases mem_insert.mp hi with rfl|hi
  · exact mark (mem_insert_self _ _) (by omega) (by omega)
  obtain ⟨hi,hR⟩ := mem_filter.mp hi
  have hm : i ∈ marked (bad n k S) k := by
    by_contra hu
    have hh := mem_Ico.mp hi
    apply hR
    exact mem_image_of_mem _ (show i ∈ J from mem_filter.mpr
      ⟨hi,fun t ht ↦ good_near (by omega) (by omega) (by omega) (by omega) hu⟩)
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hm
  rw [mem_Icc] at hj'
  exact mark hj (by omega) (by omega)

theorem six_marked {n k q : ℕ} {S : Finset (Fin k → Fin 2)} {b E : ℝ}
    (hk : 3 ≤ k) (hs : S.card ≤ k+2) (heq : 2*E < q)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ E)
    (hp : ∀ d : ℕ, 0 < d → d ≤ 2 → ∀ a : ℕ, a ≤ 1 → b*n ≤ (lagCount n d a:ℝ))
    (hu : ∀ f, budget n (k+2) 0 f →
      b*n ≤ ((k+2:ℕ):ℝ)^2 * ∑ i ∈ Ico n (2*n), f i) :
    b*n ≤ ((2*(k+2):ℕ):ℝ)^2 * ((marked (bad n k S) ((q+1)*(2*(k+2)))).card:ℝ) := by
  let L := (q+1)*(k+2)
  let p := 2*(k+2)
  have hL : k ≤ L := by unfold L; rw [Nat.succ_mul]; omega
  have hq : q ≤ L := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [show (q+1)*(2*(k+2)) = 2*L by unfold L; ring]
  let M := marked (bad n k S) (2*L)
  by_contra! h
  have h₀ : 2 ≤ (p:ℝ) := by exact_mod_cast (show 2 ≤ p by unfold p; omega)
  have h₃ : 6 ≤ ((good n k S).image (primeBlock 3)).card := by
    refine six_seed hk (by omega : k ≤ 2*L) (by omega) heq he (fun d hd hd' a ha ↦ ?_)
    have hm : 2 * (M.card:ℝ) ≤ (p:ℝ)^2 * M.card :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    exact_mod_cast (hm.trans_lt (h.trans_le (hp d hd hd' a ha)))
  obtain ⟨R,hR,hr⟩ := lift_list hk hL hs h₃
  obtain ⟨f,hf,hf'⟩ := word_budget (by omega : 0 < k+2) hR heq he
  have hle : ((k+2:ℕ):ℝ) ≤ (p:ℝ) := by
    exact_mod_cast (show k+2 ≤ p by unfold p; omega)
  exact h.not_ge ((hu f hf).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hle 2)
      (hf'.trans (Nat.cast_le.mpr (card_le_card hr)))
      (sum_nonneg (fun i _ ↦ (hf.2.1 i).1)) (sq_nonneg _)))

end RokickiConstant.MarkedMoments.Lag.Words
