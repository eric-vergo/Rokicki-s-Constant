/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerGrid
import research.PowerExcursion
import research.ProportionalDensity

/-! # Uniform separation on every proportional digit interval -/

open Filter Real
namespace RokickiConstant.Stammer
open MarkedMoments

theorem proportionalDigit_of_kernel (h : primeKernelLowerLaw) : proportionalDigitLaw := by
  intro δ hδ
  let K := max 1 (4/δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hpK := zero_lt_one.trans_le hK
  refine ⟨256 * K^2, by positivity, ?_⟩
  filter_upwards [proportional_mass hδ hK (le_max_right _ _),
    oddPrime_strictMono.tendsto_atTop.eventually (scaled_excursion h hK)]
    with n hn hx P hp hper
  let X := oddPrime n
  let k := ⌊δ*n⌋₊
  let Z := min (2*X) (oddPrime (n+k))
  have hz : X ≤ Z := le_min (by omega) (oddPrime_strictMono.monotone (Nat.le_add_right _ _))
  have hz' : Z ≤ oddPrime (n+k) := min_le_right _ _
  obtain ⟨m,hm,hw⟩ := digit_period_centered hp hz' hper
  obtain ⟨x,_,hs⟩ := hx Z hz (min_le_left _ _) m hm (hn m hm)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hw (powerWidth X) x) 2
  rw [sq_abs] at hb
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← rpow_natCast ((oddPrime n : ℝ) ^ (1/6 : ℝ)) 2, ← rpow_mul (Nat.cast_nonneg _),
    show (1/6 : ℝ) * (2 : ℕ) = 1/3 by norm_num]
  refine hs.trans ((mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2048 * K^3 * log (oddPrime n)^16 by positivity)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by decide : 3 ≤ 4))
    (show 0 ≤ log (oddPrime n)^16 * (P:ℝ)^2 by positivity)
  linarith only [h₁, show 0 ≤ K^4 * log (oddPrime n)^16 * (P:ℝ)^2 by positivity]

theorem proportionalGrid_of_kernel (h : primeKernelLowerLaw) : proportionalGridLaw :=
  proportionalGrid_of_digit (proportionalDigit_of_kernel h)

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.proportionalDigit_of_kernel
#print axioms RokickiConstant.Stammer.proportionalGrid_of_kernel
