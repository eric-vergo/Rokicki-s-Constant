/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneWeight
import research.PrimeMersenneExcess
import research.PrimeSwitchUniformOrbit

/-! # Switches at squared Mersenne translates with growing periods -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem mersenneSwitchLaw_proof : mersenneSwitchLaw := by
  obtain ⟨κ,hκ,hs⟩ := excessSwitchLaw_proof
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hs] with n hn H p h hH hp hh q P y hP hdiv a ha
  let M := p*(2^h-1)
  let D := q^2/M
  have hM : 0 < M := Nat.mul_pos hp (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hh.ne'))
  have he : 2^H = q+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hq : 1 < q := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hH; omega
  have hm : M*D = q^2 := Nat.mul_div_cancel' (dvd_pow hdiv (by decide : 2 ≠ 0))
  have he' : q ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hM
    rw [hm,sq]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) hdiv)
  have hu : ¬ D ∣ Int.natAbs 1 := by
    change ¬ D ∣ 1
    intro hx
    have := Nat.dvd_one.mp hx
    omega
  have hh' : h ≤ P := by
    have hl := (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_of_dvd (by omega : 0 < q) hdiv)
    have hz : 2^h ≤ (2:ℕ)^H := by omega
    exact ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hz).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < q))
  have hd : M*D ∣ 2^P-1 := by rw [hm]; exact square_period he

  have hy : ((1:ℕ):ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - (1:ℤ)/((M:ℝ)*D)) := by
    unfold y
    have hc' : (M:ℝ)*D = (q:ℝ)^2 := by exact_mod_cast hm
    rw [hc']
    unfold M
    rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow (n := h))]
    push_cast
    ring
  have ht := hn P (by omega) hP M D h 1 hM (by omega) hh hh' (by decide) Nat.one_le_two_pow
    hd 1 hu (orbitWeightLaw_proof H M (by omega) hM hdiv) y hy a ha
  let W := ∑ k ∈ range P, rootGridDigit 1 (q^2) k
  have hw : 2*W+(H-2) = P := mersenneWeightLaw_proof H (by omega)
  have hw' : 2*(W:ℝ)+((H:ℝ)-2) = P := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hw
    rw [Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ H)] at hcast
    push_cast at hcast
    exact hcast
  have h₀ : 2 ≤ (H:ℝ) := by exact_mod_cast (show 2 ≤ H by omega)
  have he' : |(P:ℝ)-2*W| = (H:ℝ)-2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [hm] at ht
  rw [← he']
  exact ht

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.mersenneSwitchLaw_proof
