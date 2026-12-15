/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformAgreement
import research.RootGridPrefix

/-! # A full rational block forced by three periods of agreement -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem odd_of_period {P q : ℕ} (hP : 0 < P) (hd : q ∣ 2^P-1) :
    q.Coprime 2 := by
  apply Nat.Coprime.of_dvd_left hd
  have he : 2 ∣ 2^P := dvd_pow_self _ hP.ne'
  have ht := Nat.one_le_two_pow (n := P)
  exact (show Odd (2^P-1) by rw [Nat.odd_iff]; omega).coprime_two_right

theorem nonintegral {M D : ℕ} {u : ℤ} (hu : ¬ D ∣ u.natAbs)
    (hc : (M*D).Coprime 2) (i : ℕ) (j : ℤ) :
    ¬ M*D ∣ ((2:ℤ)^i*u+j*D).natAbs := by
  intro hd
  have he : (D:ℤ) ∣ (2:ℤ)^i*u+j*D := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]
    exact (dvd_mul_left D M).trans hd)
  have hf := (dvd_add_left (dvd_mul_left (D:ℤ) j)).mp he
  have hh := Int.natAbs_dvd_natAbs.mpr hf
  norm_num [Int.natAbs_mul,Int.natAbs_pow] at hh
  exact hu (((Nat.Coprime.of_dvd_left (dvd_mul_left D M) hc).pow_right i).dvd_of_dvd_mul_left hh)

theorem template_block {P M D B i h : ℕ} {u : ℤ} {y : ℝ}
    (hP : 0 < P) (hM : 0 < M) (hD : 0 < D) (hB : B ≤ 2^P)
    (hd : M*D ∣ 2^P-1) (hu : ¬ D ∣ u.natAbs)
    (hy : (B:ℝ)*(2^h-1)*y = (M:ℝ)*(rokickiConstant - u/((M:ℝ)*D)))
    (he : ∀ j ∈ Ico i (i+3*P), fractionalBit y j = fractionalBit y (j+h)) :
    ∃ j : ℤ, ∀ k < P, rokickiDigit (i+k) = rootGridDigit (2^i*u+j*D) (M*D) k := by
  obtain ⟨v,hv⟩ := integer_of_agreement he
  have hc := odd_of_period hP hd
  refine ⟨v*B,rootGrid_prefix_of_scaled_error (by positivity) hc (nonintegral hu hc i (v*B)) ?_⟩
  have hd' : D ≤ 2^P := (Nat.le_mul_of_pos_left _ hM).trans
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hP.ne')) hd).trans (Nat.sub_le ..))
  have hm : (2:ℝ)^P * (D * (B:ℝ)) ≤ 2^(3*P) := by
    rw [show 3*P = P+(P+P) by omega,pow_add _ P (P+P),pow_add]
    gcongr <;> exact_mod_cast ‹_›
  have hx : ((M*D:ℕ):ℝ) * 2^i * rokickiConstant - ((2^i*u+v*B*D:ℤ):ℝ) =
      D * (B:ℝ) * (2^i*(2^h-1)*y-v) := by
    push_cast
    field_simp at hy
    linear_combination -((2:ℝ)^i)*hy
  rw [hx,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)*B),
    lt_div_iff₀ (by positivity),mul_comm,← mul_assoc]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(3*P))] at hv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) hv

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.template_block
