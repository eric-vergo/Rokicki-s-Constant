/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWindowTargets
import research.PrimeLagBandRate
import research.PrimeLagBandMoment

/-! # Expanding the one-sided fourth moment over the actual prime anchors -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Band

noncomputable def signedSample (n : ℕ) (right : Bool) : Tensor := fun x t z v ↦
  let Y := oddPrime n
  let Z := oddPrime (2*n)
  turnRe x * turnRe t * turnRe z * turnRe v *
    ∑ p ∈ intervalPrimes Y Z, ∏ i : Fin 4,
      clipped (depth n) Y Z (offset right p (![x,t,z,v] i))

private theorem fourth_sum (J : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ J, f i)^4 = total J (fun x t z v ↦ f x * f t * f z * f v) := by
  rw [pow_succ,pow_succ,sq]
  simp only [total,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ by ring

theorem raw_expand (n H : ℕ) (right : Bool) :
    ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), rawSide n H right p ^ 4 =
      total (Ioc 0 H) (signedSample n right) := by
  simp_rw [rawSide,fourth_sum,total]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [signedSample]
  rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    show ![x,t,z,v] 2 = z by rfl,show ![x,t,z,v] 3 = v by rfl]
  ring

private theorem total_le {F G : Tensor} {H : ℕ} (c D : ℝ)
    (h : ∀ x ∈ Ioc 0 H, ∀ t ∈ Ioc 0 H, ∀ z ∈ Ioc 0 H, ∀ v ∈ Ioc 0 H,
      F x t z v ≤ c * G x t z v + D) :
    total (Ioc 0 H) F ≤ c * total (Ioc 0 H) G + (H:ℝ)^4 * D := by
  let J := Ioc 0 H
  have he : (H:ℝ)^4 * D = ∑ _x ∈ J, ∑ _t ∈ J, ∑ _z ∈ J, ∑ _v ∈ J, D := by
    simp [J]
    ring
  rw [he]
  simp only [total,J,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x hx ↦ sum_le_sum fun t ht ↦ sum_le_sum fun z hz ↦
    sum_le_sum fun v hv ↦ h x hx t ht z hz v hv

theorem raw_compare (hr : anchorRate 4) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A → ∀ right : Bool,
      ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), rawSide n H right p ^ 4 ≤
        n * total (Ioc 0 H) (signedAnchor (depth n)) + n := by
  filter_upwards [hr A (A*4),log_top.eventually_ge_atTop 1] with n h hl H hH right
  have hp := zero_lt_one.trans_le hl
  let D := (n:ℝ)/(log n)^(A*4)
  have hD : (H:ℝ)^4 * D ≤ n := by
    unfold D
    rw [pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 4)
      (by positivity : 0 ≤ (n:ℝ)/((log n)^A)^4)).trans_eq ?_
    field_simp
  rw [raw_expand]
  refine le_trans (total_le (n:ℝ) D ?_) (add_le_add le_rfl hD)
  intro x hx t ht z hz v hv
  have ha (i : Fin 4) : ![x,t,z,v] i ≤ H := by
    fin_cases i <;> first | exact (mem_Ioc.mp hx).2 | exact (mem_Ioc.mp ht).2 |
      exact (mem_Ioc.mp hz).2 | exact (mem_Ioc.mp hv).2
  have hu := h H hH ![x,t,z,v] ha right
  dsimp only at hu
  rw [anchorIdentity_proof] at hu
  have ht' : |turnRe x * turnRe t * turnRe z * turnRe v| ≤ 1 := by
    simp only [abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (turn_abs_le _) (abs_nonneg _)
      (turn_abs_le _)) (abs_nonneg _) (turn_abs_le _)) (abs_nonneg _) (turn_abs_le _)
  unfold signedSample signedAnchor
  dsimp only
  rw [← sub_le_iff_le_add',mul_left_comm (n:ℝ),← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans
    ((le_div_iff₀' (by positivity : 0 < (log n)^(A*4))).mpr hu)

end RokickiConstant.MarkedMoments.Lag.Band
