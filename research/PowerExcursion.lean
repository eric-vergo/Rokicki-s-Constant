/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDensity
import research.PowerScale
import research.PrimeKernelLower

/-! # Uniform excursions of the centered prime race in dyadic shells -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments

private theorem main_minus_cost {X H L A N E : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (hl : 0 < L) (ha : 1/(4*L) ≤ A) (hn : X/(2*L) ≤ N) (he : E ≤ H*X/(16*L^2)) :
    H * X * A / (4*L) ≤ N * (H*A) - E := by
  have hp : 0 ≤ A := (by positivity : 0 ≤ 1/(4*L)).trans ha
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right hn (mul_nonneg hh hp)) he)
  rw [div_le_iff₀ (by positivity)] at ha
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hh hx)]

theorem powerExcursion_of_kernel (h : primeKernelLowerLaw) : powerExcursionLaw := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨ht,hs⟩ := powerScaleLaw_proof
  filter_upwards [eventually_ge_atTop 3, hs C hC, powerDensityLaw_proof,
    ht.eventually powerDensityLaw_proof] with X hx hscale hd hd' m hm
  let H := powerWidth X
  obtain ⟨hh,hcube,hx',hq,hw,he⟩ := hscale
  have hl : 0 < log X := log_pos (by exact_mod_cast (by omega : 1 < X))
  have ha : 1 / (4 * log X) ≤ primeMass H := by
    refine le_trans ?_ hd'.1
    have hle : H ≤ X := by change 2 * H < X at hx'; omega
    have hH : (1 : ℝ) < H := by exact_mod_cast (show 1 < H from hh)
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (log_pos hH))
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr hle))
      (by norm_num)
  have hk := h X (2*X) H m hx (by omega) (by omega) hh hx' (by simpa [H] using hq) hm
  have hmix : H * (X : ℝ) * primeMass H / (4 * log X) ≤
      ∑ ℓ ∈ testPrimes H, primeKernel X (2*X) H ℓ m := by
    push_cast at hk
    exact (main_minus_cost (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ha (hd.2 m hm) he).trans hk
  obtain ⟨x,hx₁,hseg⟩ := finiteExcursionLaw_proof X H (log X) m hx hh hcube hl ha hmix
  refine ⟨x,hx₁,hw.trans ?_⟩
  change 2 * (H : ℝ) * log X ^ 13 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hseg (pow_nonneg hl.le 13)]

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.powerExcursion_of_kernel
