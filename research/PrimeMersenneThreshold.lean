/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneColumn

/-! # Counting the first bits on an equally spaced odd grid -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem first_bit {q v : ℕ} (hq : 0 < q) (hv : v < q^2) :
    rootGridDigit v (q^2) 0 = if q^2 ≤ 2*v then 1 else 0 := by
  let x := (2:ℝ) * (v/((q^2:ℕ):ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 2 := by
    unfold x
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hv) (by norm_num)
  have he : 1 ≤ x ↔ q^2 ≤ 2*v := by
    unfold x
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    norm_cast
  unfold rootGridDigit
  rw [Int.cast_natCast,zero_add,pow_one]
  split
  next h =>
    rw [show ⌊x⌋ = 1 by rw [Int.floor_eq_iff]; norm_num; exact ⟨he.mpr h,hx'⟩]
    decide
  next h =>
    rw [Int.floor_eq_zero_iff.mpr ⟨hx,lt_of_not_ge (mt he.mp h)⟩]
    decide

private theorem threshold_aux {q a r : ℕ} (hq : q%2 = 1) (ha : a < q) :
    q^2 ≤ 2*(a+r*q) ↔ q/2+(if 2*a < q then 1 else 0) ≤ r := by
  have hq' : q = 2*(q/2)+1 := by omega
  have he : q^2 = 2*(q/2)*q+q := by nlinarith only [congrArg (· * q) hq']
  rw [he]
  rcases lt_trichotomy r (q/2) with hr|hr|hr
  · have hx := Nat.mul_le_mul_right q (show r+1 ≤ q/2 by omega)
    split <;> constructor <;> intro h <;> first | omega | nlinarith
  · subst r
    split <;> constructor <;> intro h <;> first | omega | nlinarith
  have hx := Nat.mul_le_mul_right q (show q/2+1 ≤ r by omega)
  split <;> constructor <;> intro h <;> first | omega | nlinarith

theorem threshold {q a : ℕ} (hq : q%2 = 1) (ha : a < q) :
    ∑ r ∈ range q, rootGridDigit (↑(a+r*q:ℕ)) (q^2) 0 =
      q/2+(if 2*a < q then 0 else 1) := by
  let c := q/2+(if 2*a < q then 1 else 0)
  have ht : ∑ r ∈ range q, rootGridDigit (↑(a+r*q:ℕ)) (q^2) 0 =
      ∑ r ∈ range q, if c ≤ r then 1 else 0 := by
    refine sum_congr rfl fun r hr ↦ ?_
    have hv := Nat.mul_le_mul_right q (show r+1 ≤ q from mem_range.mp hr)
    rw [first_bit (by omega : 0 < q) (by nlinarith)]
    simp only [threshold_aux hq ha,c]
  rw [ht,← sum_filter,show {r ∈ range q | c ≤ r} = Ico c q by ext; simp [and_comm],
    sum_const,Nat.card_Ico,smul_eq_mul,mul_one]
  unfold c
  split <;> omega

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.threshold
