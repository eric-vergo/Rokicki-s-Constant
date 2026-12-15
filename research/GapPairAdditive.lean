/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapInformationLayers
import research.GapPairSmallSets

/-! # Additive entropy deficiency on the same starts as the pair test -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem pair_cost_lower {N k D : ℕ} {C : ℝ} (hc : 0 < C) (hn : 1 < N) (hk : 4*k ≤ N)
    (h : ∀ u : ℝ, 1 ≤ u → ∀ S : Finset (Fin k → ℕ), ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, pairWord k i ∈ S) →
      (I.card:ℝ) ≤ N/u + S.card * (C*u^D*N) / (log N)^k) :
    k * log (log N) - (log C + 8*((D:ℝ)+1)*log 2) ≤ pairEntropy N k := by
  have hm : 0 < (↑(N-2*k):ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have hs : Ico N (2*N-2*k) ⊆ Ico N (2*N) := Ico_subset_Ico le_rfl (Nat.sub_le ..)
  have hu := entropy_of_scales (Y := pairWord k) (I := Ico N (2*N-2*k))
    (D := D) (Nat.cast_nonneg N) (pow_pos hx k) hc
    (fun u hu S I hi ↦ h u hu S I (hi.trans hs))
  rw [Nat.card_Ico,show 2*N-2*k-N=N-2*k by omega,log_pow] at hu
  unfold pairEntropy
  apply (le_div_iff₀ hm).mpr
  have hv : (N:ℝ) ≤ 2*↑(N-2*k) := by exact_mod_cast (show N ≤ 2*(N-2*k) by omega)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  linarith only [hu,mul_le_mul_of_nonneg_right hv
    (show 0 ≤ ((D:ℝ)+1)*log 2 by positivity)]

theorem pairAdditiveLaw_proof : pairAdditiveLaw := by
  intro k
  obtain ⟨C,hC,h⟩ := pairSmallSetLaw_proof k
  let D := k+2*(2*k+1)^2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log C + 8*((D:ℝ)+1)*log 2,add_pos_of_nonneg_of_pos (log_nonneg hC) (by positivity),?_⟩
  filter_upwards [h,eventually_gt_atTop 1,eventually_ge_atTop (4*k)] with N hN hn hk
  exact pair_cost_lower (zero_lt_one.trans_le hC) hn hk hN

end RokickiConstant.GapCarry
