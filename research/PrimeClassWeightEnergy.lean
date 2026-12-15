/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWeightEnergyTargets
import Mathlib.Tactic.Linarith

/-! # Quadratic energy from real rank budgets -/

open Finset
namespace RokickiConstant.PrimeClass

private theorem weighted_estimate {p : ℕ → ℕ} {n H P : ℕ} {v : ℕ → ℝ} {f : ℕ → ℝ}
    (hp : StrictMono p) (hf : weightedBudget v n P f) (x : ℕ) :
    rankWindow p v n H x ^2 ≤ 32*(P:ℝ)^2 + 4*H*rankWindow p f n H x := by
  let S := (Ico n (2*n)).filter (fun i ↦ p i ∈ Ico x (x+H))
  have hr : rankWindow p v n H x = ∑ i ∈ S, v i := by
    unfold S rankWindow
    rw [sum_filter]
  have hf' : rankWindow p f n H x = ∑ i ∈ S, f i := by
    unfold S rankWindow
    rw [sum_filter]
  have hcard : S.card ≤ H := by
    have hsub : S.image p ⊆ Ico x (x+H) := by
      intro y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hk).2
    have h := card_le_card hsub
    rwa [card_image_of_injective _ hp.injective,Nat.card_Ico,Nat.add_sub_cancel_left] at h
  have hu : rankWindow p f n H x ≤ 2*H := by
    rw [hf']
    have h := sum_le_card_nsmul S f 2 (fun k _ ↦ (hf.1 k).2)
    rw [nsmul_eq_mul] at h
    linarith [show (S.card:ℝ) ≤ H by exact_mod_cast hcard]
  have hl : 0 ≤ rankWindow p f n H x := by
    rw [hf']
    exact sum_nonneg (fun k _ ↦ (hf.1 k).1)
  have hD : |rankWindow p v n H x| ≤ 4*P + rankWindow p f n H x := by
    rw [hr,hf']
    by_cases hS : S.Nonempty
    · let a := S.min' hS
      let b := S.max' hS
      have ha : a ∈ S := S.min'_mem hS
      have hb : b ∈ S := S.max'_mem hS
      have hab : a ≤ b := S.min'_le _ hb
      simp only [S,mem_filter,mem_Ico] at ha hb
      have he : S = Ico a (b+1) := by
        ext k
        rw [mem_Ico]
        constructor
        · intro hk
          exact ⟨S.min'_le _ hk,Nat.lt_succ_of_le (S.le_max' _ hk)⟩
        · rintro ⟨h₁,h₂⟩
          have hv := hp.monotone h₁
          have hw := hp.monotone (Nat.le_of_lt_succ h₂)
          simp only [S,mem_filter,mem_Ico]
          omega
      rw [he]
      exact hf.2 _ _ ha.1.1 (by omega) (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hS,sum_empty,sum_empty,abs_zero]
      positivity
  have hsq := sq_le_sq' (abs_le.mp hD).1 (abs_le.mp hD).2
  nlinarith only [hsq,sq_nonneg (4*(P:ℝ)-rankWindow p f n H x),mul_le_mul_of_nonneg_right hu hl]

theorem weightedEnergyLaw_proof : weightedEnergyLaw := by
  intro p v n H hp hh P f hf
  refine (sum_le_sum (s := range (p (2*n)))
    (fun x _ ↦ weighted_estimate (H := H) hp hf x)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,rankWindow_sum hp hh f]
  ring

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.weightedEnergyLaw_proof
