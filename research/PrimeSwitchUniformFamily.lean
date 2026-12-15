/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformOrbit

/-! # Specializing to every lag whose Mersenne number divides the modulus -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem orbitSwitchLaw_of_uniform (hs : uniformLaw) : orbitSwitchLaw := by
  intro ε hε
  obtain ⟨c,hc,ht⟩ := hs ε hε
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [ht A hA] with n hn H p h hH hp hh q P hP hdiv a ha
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
  apply hn P (by omega) hP M D h 1 hM (by omega) hh hh' (by decide) Nat.one_le_two_pow hd 1
    hu (orbitWeightLaw_proof H M hH hM hdiv) _ _ a ha
  have hc' : (M:ℝ)*D = (q:ℝ)^2 := by exact_mod_cast hm
  rw [hc']
  unfold M
  rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_two_pow (n := h))]
  push_cast
  ring

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.orbitSwitchLaw_of_uniform
