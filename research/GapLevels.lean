/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapLevelTargets
import research.GapBoundedChain
import research.GapSlots

/-! # Existence of coherent packing levels -/

open Finset
namespace RokickiConstant.GapModel

private def factor (M B K : ℕ) : ℕ :=
  M * Nat.factorial B * Nat.factorial (2^K) * (B*K+1)

theorem levelsLaw_proof : levelsLaw := by
  intro M hm
  choose K hk ht using boundedChainLaw_proof
  let f := fun B ↦ factor M B (K B)
  have hf (B : ℕ) : 0 < f B := by unfold f factor; positivity
  let r := fun B ↦ ∏ i ∈ range (B+1), f i
  have hr (B : ℕ) : 0 < r B := prod_pos fun i _ ↦ hf i
  have hd (B : ℕ) : f B ∣ r B := dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self B))
  have hmono : Monotone r := by
    apply monotone_nat_of_le_succ
    intro B
    apply Nat.le_of_dvd (hr _)
    unfold r
    rw [prod_range_succ _ (B+1)]
    exact dvd_mul_right ..
  have hb (B : ℕ) : B*K B < r B := by
    have h : B*K B+1 ∣ f B := dvd_mul_left _ _
    exact Nat.le_of_dvd (hr _) (h.trans (hd B))
  have hdiv (B k : ℕ) (hp : 0 < k) (hl : k ≤ K B) :
      M * Nat.factorial B * (2^k-1) ∣ r B := by
    refine dvd_trans ?_ (hd B)
    refine dvd_trans (mul_dvd_mul_left _ (Nat.dvd_factorial ?_ ?_)) (dvd_mul_right ..)
    · exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')
    · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hl)
  have hm' (B : ℕ) : M * Nat.factorial B ∣ r B :=
    (dvd_mul_right _ _).trans (hdiv B 1 one_pos (hk B))
  choose Q z hq hz using fun B ↦ slotLaw_proof _ (hr B)
  exact ⟨fun B ↦ ⟨K B, r B, Q B, z B, hk B, hq B, hb B, hm' B, hdiv B, ht B, hz B⟩,
    hmono⟩

end RokickiConstant.GapModel
