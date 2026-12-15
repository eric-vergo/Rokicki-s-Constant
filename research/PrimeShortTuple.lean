/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeShortDenominator

/-! # Polynomial cost per prime for all short tuples -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

private theorem local_survival {B : ℕ} {T : Finset ℕ} (h : 2*T.card ≤ B)
    (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ B.factorial*∏ d ∈ differences T, d) :
    2*T.card < p ∧ localCount T p p = T.card := by
  let : Fact p.Prime := ⟨hp⟩
  have hn' (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (he : (a:ZMod p) = b) : a ≤ b := by
    by_contra! ht
    apply hn
    have hd : p ∣ a-b := by rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht.le,he,sub_self]
    exact dvd_mul_of_dvd_right
      (hd.trans (dvd_prod_of_mem (fun d ↦ d) (difference_mem ha hb ht))) _
  refine ⟨h.trans_lt (lt_of_not_ge fun he ↦
    hn (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos he) _)),?_⟩
  rw [localCount_prime]
  apply card_image_of_injOn
  intro a ha b hb he
  exact le_antisymm (hn' a b ha hb (neg_inj.mp he)) (hn' b a hb ha (neg_inj.mp he.symm))

private theorem short_error {r : ℕ} {x z : ℝ} (hx : 0 < x) (hh : r*log x ≤ x/2)
    (hz : 0 ≤ z) (ht : z ≤ 2*exp (x/8)) : (z+z^4)*x^r ≤ 18*exp x := by
  have hl := pow_le_pow_left₀ hz ht 4
  rw [mul_pow,← exp_nat_mul,show ↑(4:ℕ)*(x/8)=x/2 by push_cast;ring] at hl
  have h₁ : z+z^4 ≤ 18*exp (x/2) := by
    linarith only [hl,ht,exp_le_exp.mpr (show x/8 ≤ x/2 by linarith)]
  have h₂ : x^r ≤ exp (x/2) :=
    (log_le_iff_le_exp (by positivity)).mp (by rw [log_pow];exact hh)
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add,add_halves]

theorem shortTupleLaw_proof : shortTupleLaw := by
  intro X r B hX hr hh hB T hc hd
  let D := ∏ d ∈ differences T, d
  have hD : 0 < D := prod_pos fun _ he ↦ difference_pos he
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hl : 2*T.card ≤ B := by rw [hc]; nlinarith
  let x := log X
  have hx : 0 < x := log_pos (by exact_mod_cast hX : 1 < (X:ℝ))
  let t := x/(8*r)
  let Y := ⌊exp t⌋₊
  have ht : 0 < t := by unfold t; positivity
  have hY : 0 < Y := Nat.le_floor (by simpa using one_le_exp_iff.mpr ht.le)
  obtain ⟨G,hg,hd',hp⟩ := finite_bound_of_localCount T (M := B.factorial*D)
    (pow_pos hY r) (local_survival hl) X
  have hG := zero_lt_one.trans_le hg
  rw [hc] at hd'
  have ht' : t ≤ log ((Y:ℝ)+1) := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.lt_floor_add_one _).le
  let A : ℝ := 16*r*B
  have ha : 1 ≤ A := by
    unfold A
    exact_mod_cast (show 0 < 16*r*B by positivity)
  have ha' := zero_lt_one.trans_le ha
  have hmain : x^r / G ≤ 2*A^r := by
    have hv := (short_denominator Y hb hB hD hd).trans hd'
    have hw := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right ht' (by positivity : (0:ℝ) ≤ 2*B)) r)
      (by norm_num : (0:ℝ) ≤ 2)).trans hv
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hw)
      (pow_nonneg ha'.le r)
    rw [← mul_pow,show t/(2*B)*A=x by unfold t A;field_simp;norm_num] at hu
    exact (div_le_iff₀ hG).mpr (hu.trans_eq (by ring))
  let z := ((Y^r:ℕ):ℝ)+1
  have hz : z ≤ 2*exp (x/8) := by
    have he : (Y:ℝ)^r ≤ exp (x/8) := by
      refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos t).le) r).trans_eq ?_
      rw [← exp_nat_mul,show (r:ℝ)*t=x/8 by unfold t;field_simp]
    unfold z
    rw [Nat.cast_pow]
    linarith only [he,one_le_exp_iff.mpr (show 0 ≤ x/8 by positivity)]
  have herr := short_error hx hh (by unfold z; positivity : 0 ≤ z) hz
  rw [show exp x = X from exp_log (by positivity)] at herr
  have hcoeff : 18+2*A^r ≤ (320*r*(B:ℝ))^r := by
    rw [show 320*r*(B:ℝ)=20*A by unfold A;ring,mul_pow (20:ℝ) A]
    have hm := le_self_pow₀ (show (1:ℝ) ≤ 20 by norm_num) hr.ne'
    linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg ha'.le r),one_le_pow₀ ha (n := r)]
  have hx' : (X:ℝ)/G*x^r = X*(x^r/G) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))
  have he : z^4/G^2 ≤ z^4 := div_le_self (by unfold z; positivity) (one_le_pow₀ hg)
  have hu := mul_le_mul_of_nonneg_right (hp.trans (add_le_add le_rfl he)) (pow_nonneg hx.le r)
  change _ * x^r ≤ (z+X/G+z^4)*x^r at hu
  linarith only [hu,herr,hx',mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

end RokickiConstant.PrimeTupleSelberg
