/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagIntervalTailTargets
import research.PrimeLagHighTrim

/-! # Selecting one width and preserving its exact clipping threshold -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

theorem some_of_average (h : averagedOffTailLaw) : someOffTailLaw := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun K₀ ↦ ?_⟩
  obtain ⟨K,hK,h⟩ := h K₀
  refine ⟨K,hK,fun A ↦ ?_⟩
  filter_upwards [h A] with n hu d hd hs
  by_contra! hn
  have hm : d ≤ C*d := by simpa using Nat.mul_le_mul_right d hC
  exact (not_lt_of_ge (hu d hd hs)) (sum_lt_sum_of_nonempty
    ⟨d,mem_Icc.mpr ⟨le_rfl,hm⟩⟩ hn)

theorem wider_transfer {n H d m C : ℕ} {κ K : ℝ} {T : ℕ → ℝ} (hk : 0 < K)
    (hd : 0 < d) (hm : m ∈ Icc d (C*d)) (hh : 0 < H)
    (hb : ((oddPrime (2*n):ℝ)+H) * m^2 ≤ κ * H * n / 2)
    (hp : κ * H * n ≤ projection n H T)
    (ht : residual n H T (K*m) ≤ κ * H * n / 8) :
    κ * n ≤ 8 * K * C * d * lagMatches n d := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  have h₀ := hd.trans_le h₁
  have he : K * m / d * d = K*m := div_mul_cancel₀ _ (by positivity)
  have hb' : ((oddPrime (2*n):ℝ)+H) * d^2 ≤ κ * H * n / 2 := by
    refine le_trans ?_ hb
    gcongr
  have hv := trimTransferLaw_proof n H d T κ (K*m/d) (by positivity) hh hb' hp (by rwa [he])
  rw [mul_assoc (8:ℝ),he,← mul_assoc] at hv
  refine hv.trans ?_
  rw [mul_assoc (8*K) (C:ℝ) (d:ℝ)]
  gcongr
  exact_mod_cast h₂

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.some_of_average
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.wider_transfer
