/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassPacketTargets
import research.PrimeClassEnergyTargets

/-! # Deterministic cost of a signed projection at a physical scale -/

open Finset Real
namespace RokickiConstant.PrimeClass

theorem cost {n H P L Z M Q F D T : ℝ} (hn : 0 < n) (hl : 0 < L) (hh : 0 < H)
    (hu : Z ≤ 4*n*L) (hm : 1 ≤ 4*L*M) (hb : 16*Q*H ≤ n)
    (hp : 40000*L^3*P^2 ≤ H) (hD : 0 ≤ D)
    (he : D ≤ 32*Z*P^2 + 4*H^2*F) (ht : T ≤ 2*Z*H*M + 4*Q*H^2)
    (hc : (H*n*M/2)^2 ≤ D*T) : n ≤ 1200*L^2*H*F := by
  have hM : 0 < M := by
    by_contra! h
    linarith only [hm,mul_nonpos_of_nonneg_of_nonpos hl.le h]
  have hT : T ≤ 9*n*L*H*M := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ H*M),
      mul_le_mul_of_nonneg_right hb hh.le,mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ n*H)]
  have h₁ : H*n*M ≤ 36*D*L := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < H*n*M)).mp
    linarith only [hc.trans (mul_le_mul_of_nonneg_left hT hD)]
  have h₂ : H*n ≤ 144*L^2*D := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ H*n)]
  have h₃ : D ≤ 128*n*L*P^2 + 4*H^2*F := by
    linarith only [he,mul_le_mul_of_nonneg_right hu (sq_nonneg P)]
  have h₄ : n ≤ 1152*L^2*H*F := by
    apply (mul_le_mul_iff_right₀ hh).mp
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg L),
      mul_le_mul_of_nonneg_left hp hn.le,mul_pos hh hn]
  linarith only [h₄,hn]

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.cost
