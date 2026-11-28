/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.AdaptivePredictionTargets
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! # Rational square queries as characters of reduced residue classes -/

open Finset Filter
namespace RokickiConstant.PNT.AdaptivePrediction

/-- Multiplying a rational by the square of its denominator clears the denominator. -/
def rationalLabel (q : ℚˣ) : ℤ := (q:ℚ).num * (q:ℚ).den

theorem rationalLabel_ne_zero (q : ℚˣ) : rationalLabel q ≠ 0 := by
  simp [rationalLabel,Rat.num_ne_zero.mpr (Units.ne_zero q),Rat.den_ne_zero]

private theorem jacobi_mod {a : ℤ} {M b : ℕ} (hb : Odd b) (h₂ : 2 ∣ M)
    (h : 4*a.natAbs ∣ M) : jacobiSym a (b%M) = jacobiSym a b := by
  rw [jacobiSym.mod_right a (hb.mod_even (even_iff_two_dvd.mpr h₂)),
    Nat.mod_mod_of_dvd _ h,← jacobiSym.mod_right a hb]

/-- The quadratic character in the prime-modulus variable on units of a common modulus. -/
noncomputable def queryCharacter (a : ℤ) (M : ℕ) [NeZero M] (h₈ : 8 ∣ M)
    (h : 4*a.natAbs ∣ M) : (ZMod M)ˣ →* ℤ where
  toFun u := jacobiSym a (u : ZMod M).val
  map_one' := by
    have hM := Nat.le_of_dvd (NeZero.pos M) h₈
    simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<M by omega)]
  map_mul' u v := by
    have h₂ : 2 ∣ M := dvd_trans (by decide : 2 ∣ 8) h₈
    have hodd (u : (ZMod M)ˣ) : Odd (u : ZMod M).val :=
      ((ZMod.val_coe_unit_coprime u).of_dvd_right h₂).odd_of_right
    rw [Units.val_mul,ZMod.val_mul,jacobi_mod ((hodd u).mul (hodd v)) h₂ h]
    exact jacobiSym.mul_right' a (by obtain ⟨k,hk⟩ := hodd u; omega)
      (by obtain ⟨k,hk⟩ := hodd v; omega)

theorem rationalSquare_iff {q : ℚˣ} {p : ℕ} (hp : p.Prime) (h : p.Coprime (rationalLabel q).natAbs) :
    rationalSquare q p = true ↔ jacobiSym (rationalLabel q) p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hg : (rationalLabel q).gcd p = 1 := h.symm
  have hn : ¬p ∣ (q:ℚ).den := by
    intro hd
    have hprod : p ∣ (rationalLabel q).natAbs := by
      simpa [rationalLabel,Int.natAbs_mul] using dvd_mul_of_dvd_right hd ((q:ℚ).num.natAbs)
    exact hp.not_dvd_one (h ▸ Nat.dvd_gcd (dvd_refl _) hprod)
  have hden : ((q:ℚ).den : ZMod p) ≠ 0 := fun hz ↦ hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have heq : IsSquare (((q:ℚ).num : ZMod p) / ((q:ℚ).den : ZMod p)) ↔
      IsSquare ((rationalLabel q : ℤ) : ZMod p) := by
    simp only [rationalLabel,Int.cast_mul,Int.cast_natCast]
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨r*(q:ℚ).den,?_⟩
      field_simp at hr
      linear_combination ((q:ℚ).den : ZMod p) * hr
    · rintro ⟨r,hr⟩
      refine ⟨r/(q:ℚ).den,?_⟩
      field_simp
      linear_combination hr
  simp only [rationalSquare,dite_eq_left hp,decide_eq_true_eq,heq]
  rcases jacobiSym.eq_one_or_neg_one hg with h₁ | h₁
  · simp [h₁,ZMod.isSquare_of_jacobiSym_eq_one h₁]
  · simp [h₁,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp h₁]

end RokickiConstant.PNT.AdaptivePrediction
