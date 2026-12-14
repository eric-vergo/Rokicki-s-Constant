/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapTensorTargets

/-! # Arbitrarily large shared diagonals in a bounded integral gap-carry model -/

open Finset
namespace RokickiConstant.GapTensor

private noncomputable def carry (n : ℕ) : ℕ := by
  classical
  exact if ∃ t : ℕ, t ^ 2 = n then 6 else 4

private noncomputable def gap (n : ℕ) : ℕ := 2 * carry n - carry (n + 1)

private theorem carry_cases (n : ℕ) : carry n = 4 ∨ carry n = 6 := by
  unfold carry; split <;> simp

private theorem gap_bounds (n : ℕ) : 0 < gap n ∧ Even (gap n) ∧ gap n ≤ 8 := by
  unfold gap
  rcases carry_cases n with h | h <;> rcases carry_cases (n+1) with h' | h' <;> rw [h,h'] <;> decide

private theorem tail_eq_carry (n : ℕ) : tail gap n = carry n := by
  let f (j : ℕ) : ℝ := (carry (n+j) : ℝ) / 2 ^ j
  have hs : Summable f := by
    apply Summable.of_norm_bounded (g := fun j : ℕ ↦ 6 * (1 / 2 : ℝ)^j)
      (summable_geometric_two.mul_left 6)
    intro j
    change ‖(carry (n+j):ℝ)/2^j‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),one_div_pow,mul_one_div]
    gcongr
    rcases carry_cases (n+j) with h | h <;> norm_num [h]
  have ht : Summable (fun j ↦ f (j+1)) := (summable_nat_add_iff 1).mpr hs
  have eqterm (j : ℕ) : (gap (n + j) : ℝ) / 2^(j+1) = f j - f (j+1) := by
    have hh : carry (n+j+1) ≤ 2 * carry (n+j) := by
      rcases carry_cases (n+j+1) with h | h <;> rcases carry_cases (n+j) with h' | h' <;> omega
    unfold gap
    rw [Nat.cast_sub hh]
    simp only [f,Nat.cast_mul,Nat.cast_ofNat,pow_succ,Nat.add_assoc]
    field_simp
  rw [tail,tsum_congr eqterm,hs.tsum_sub ht]
  have hsum := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsum
  have hzero : f 0 = carry n := by simp [f]
  linarith

private theorem walk_hasSum :
    HasSum (fun n ↦ ((3 + ∑ i ∈ range n, gap i : ℕ) : ℝ) / 2 ^ (n + 1)) 9 := by
  let x (n : ℕ) := 3 + ∑ i ∈ range n, gap i
  have hx (n : ℕ) : x (n+1) = x n + gap n := by simp [x,sum_range_succ,add_assoc]
  have hbound (n : ℕ) : x n ≤ 3 + 8 * n := by
    induction n with
    | zero => simp [x]
    | succ n ih => rw [hx]; have := (gap_bounds n).2.2; omega
  let f (n : ℕ) : ℝ := ((x n : ℝ) + carry n) / 2^n
  have hg : Summable (fun n : ℕ ↦ (n:ℝ) * (1/2:ℝ)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num)
  have hf : Summable f := by
    apply Summable.of_norm_bounded (g := fun n : ℕ ↦ 9*(1/2:ℝ)^n + 8*((n:ℝ)*(1/2:ℝ)^n))
      ((summable_geometric_two.mul_left 9).add (hg.mul_left 8))
    intro n
    change ‖((x n:ℝ)+carry n)/2^n‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div_pow]
    have xb : (x n:ℝ) ≤ 3+8*(n:ℝ) := by exact_mod_cast hbound n
    have cb : (carry n:ℝ) ≤ 6 := by rcases carry_cases n with h | h <;> norm_num [h]
    field_simp
    linarith
  have ht : Summable (fun n ↦ f (n+1)) := (summable_nat_add_iff 1).mpr hf
  have he (n : ℕ) : (x n:ℝ)/2^(n+1) = f n - f (n+1) := by
    have hh : carry (n+1) ≤ 2*carry n := by
      rcases carry_cases n with h | h <;> rcases carry_cases (n+1) with h' | h' <;> omega
    simp only [f,hx,gap,Nat.cast_add,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    field_simp; ring
  have hsum := hf.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at hsum
  have hzero : f 0 = 9 := by
    have hz : ∃ t : ℕ, t^2=0 := ⟨0, rfl⟩
    norm_num [f,x,carry,hz]
  have H := hf.hasSum.sub ht.hasSum
  rw [show (∑' n, f n) - (∑' n, f (n+1)) = 9 by linarith] at H
  exact H.congr_fun he

/-- An integral discounted tail stream can contain exact shared-index diagonals of every size. -/
theorem integralIdentityWindows_proof : integralIdentityWindows := by
  refine ⟨gap, gap_bounds, fun n ↦ ?_, walk_hasSum, fun d ↦ ?_⟩
  · rw [tail_eq_carry]; rcases carry_cases n with h | h <;> simp [h]
  let t := 2*d+1
  let a := t^2 - (d-1)
  refine ⟨a, ?_⟩
  funext i j
  let u := a + i.val + (d-1-j.val)
  have ht : 0 < t := by dsimp [t]; omega
  have htd : d ≤ t := by dsimp [t]; omega
  have hsq : t ≤ t^2 := by simpa [pow_two] using Nat.le_mul_self t
  have hi := i.isLt
  have hj := j.isLt
  have huv : u+j.val = t^2+i.val := by dsimp [u,a]; omega
  have hu : (∃ s : ℕ, s^2=u) ↔ i=j := by
    constructor
    · rintro ⟨s,hs⟩
      have hst : s=t := by
        rcases lt_trichotomy s t with h | h | h
        · have hm := Nat.mul_self_le_mul_self (show s+1 ≤ t by omega)
          have hm' := Nat.mul_self_le_mul_self (show s ≤ t-1 by omega)
          have hpred : t-1+1=t := by omega
          nlinarith [Nat.zero_le i.val]
        · exact h
        · have hm := Nat.mul_self_le_mul_self (show t+1 ≤ s by omega)
          nlinarith [Nat.zero_le j.val]
      exact Fin.ext (by subst s; omega)
    · rintro rfl; exact ⟨t, by omega⟩
  change (tail gap u - 4)/2 = _
  rw [tail_eq_carry]
  classical
  by_cases he : i=j
  · norm_num [carry,hu.mpr he,he,Matrix.one_apply]
  · have h : ¬ ∃ t : ℕ, t ^ 2 = u := fun hh ↦ he (hu.mp hh)
    simp [carry,h,he]

/-- A zero-error integral decomposition of the shared diagonal cannot lower the
matrix rank through the divisible part: the remaining determinant is odd. -/
theorem det_mod_two_of_identity {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℤ)
    (h : Z.map (fun z ↦ (z : ZMod 2)) = 1) : (Z.det : ZMod 2) = 1 := by
  rw [Int.cast_det, h, Matrix.det_one]

end RokickiConstant.GapTensor
