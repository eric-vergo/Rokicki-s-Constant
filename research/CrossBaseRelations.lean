/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Irrational
import RokickiConstant.General.Decoding

/-! # Integer linear relations between the original constant and its sparse-base values -/

open Finset Real

namespace RokickiConstant.CrossBase

/-- Separate the binary power in the coefficient of the sparse-base value. -/
def relation (k v m : ℕ) (A B : ℤ) : Prop :=
  (A : ℝ) + B * rokickiConstant = m * (2 : ℝ) ^ v * rokickiConstantBase (2 ^ k)

/-- Every relation with nonzero binary coefficient has a large sparse-base coefficient
even after removing an arbitrary power of two. -/
def coefficientBound : Prop := ∀ k v m : ℕ, 2 ≤ k → 0 < m → ∀ A B : ℤ, B ≠ 0 →
  relation k v m A B → 2 ^ k - 1 ≤ m

/-- In any relation the dilation exponent divides each period of doubling modulo the odd
part of the sparse coefficient. -/
def periodObstruction : Prop := ∀ k v m : ℕ, 2 ≤ k → 0 < m → Odd m → ∀ A B : ℤ, B ≠ 0 →
  relation k v m A B → ∀ t : ℕ, 0 < t → m ∣ 2 ^ t - 1 → k ∣ t

/-- A binary run can be shifted to begin at any required residue of the index. -/
private theorem aligned_run {d : ℕ → ℕ} {c : ℕ} (hr : ∀ L, ∃ n, ∀ j < L, d (n + j) = c)
    {k : ℕ} (hk : 0 < k) (v L : ℕ) :
    ∃ i l, i + v = k * l ∧ ∀ j < L, d (i + j) = c := by
  obtain ⟨n, hn⟩ := hr (L + k)
  let r := (n + v) % k
  have hrk : r < k := Nat.mod_lt _ hk
  have ht : r + k * ((n + v) / k) = n + v := Nat.mod_add_div _ _
  refine ⟨n + (k - r), (n + v) / k + 1, ?_, fun j hj ↦ ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · simpa [Nat.add_assoc] using hn ((k - r) + j) (by omega)

/-- A binary alphabet in base b confines every tail to the interval from zero to 1/(b−1). -/
private theorem tail_bounds {b : ℕ} (hb : 2 ≤ b) (l : ℕ) :
    expansionTail b rokickiDigit l ∈ Set.Icc 0 (1 / ((b : ℝ) - 1)) := by
  have hb₁ : 0 < (b : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < b by omega))
  have hd (n) : (b - 1) * rokickiDigit n < b := by
    have h := rokickiDigit_le_one n
    interval_cases rokickiDigit n <;> simp <;> omega
  have hu := (expansionTail_mem_Icc hb hd l).2
  have he : expansionTail b (fun n ↦ (b - 1) * rokickiDigit n) l =
      ((b : ℝ) - 1) * expansionTail b rokickiDigit l := by
    rw [expansionTail, expansionTail, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, mul_div_assoc]
  refine ⟨tsum_nonneg (fun _ ↦ by positivity), (le_div_iff₀ hb₁).mpr ?_⟩
  linarith [he]

private theorem lattice_identity {k v m i l : ℕ} {A B : ℤ} (hk : 2 ≤ k)
    (hi : i + v = k * l) (h : relation k v m A B) :
    ∃ z : ℤ, (B : ℝ) * binaryTail rokickiDigit i -
      m * expansionTail (2 ^ k) rokickiDigit l = z := by
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := by exact Nat.le_self_pow (by omega) _
  let P : ℕ := ∑ j ∈ range l, rokickiDigit j * b ^ (l - 1 - j)
  have hp : (b : ℝ) ^ l * rokickiConstantBase b - expansionTail b rokickiDigit l = P := by
    have hh := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (rokickiDigit_le_one j).trans_lt
      (by omega : 1 < b)) l
    simpa [P, rokickiConstantBase] using hh
  have hx := two_pow_mul_rokickiConstant_sub_oeisA362583 i
  change (A : ℝ) + B * rokickiConstant = m * (2 : ℝ) ^ v * rokickiConstantBase b at h
  have hpw : (2 : ℝ) ^ i * 2 ^ v = (b : ℝ) ^ l := by simp [b, ← pow_add, ← pow_mul, hi]
  refine ⟨(m : ℤ) * P - B * oeisA362583 i - A * 2 ^ i, ?_⟩
  change (B : ℝ) * binaryTail rokickiDigit i - m * expansionTail b rokickiDigit l = _
  push_cast
  have hh := congrArg (fun x : ℝ ↦ 2 ^ i * x) h
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at hx
  have hshift : (2 : ℝ)^i * (m * 2^v * rokickiConstantBase b) =
      m * ((b : ℝ)^l * rokickiConstantBase b) := by rw [← hpw]; ring
  rw [hshift] at hh
  linear_combination hh - (B : ℝ) * hx + (m : ℝ) * hp

/-- Both constant prime-residue runs imply the coefficient obstruction for values in two bases. -/
theorem coefficientBound_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : coefficientBound := by
  intro k v m hk hm A B hB hrel
  by_contra! hsmall
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  have hb₁ : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hm' : (m : ℝ) < b - 1 := by
    change m < b - 1 at hsmall
    have h : (m : ℝ) + 1 < b := by exact_mod_cast (show m + 1 < b by omega)
    linarith
  let g : ℝ := 1 - m / (b - 1 : ℝ)
  have hg : 0 < g := sub_pos.mpr ((div_lt_one (by linarith)).mpr hm')
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (|(B : ℝ)| / g) (by norm_num : (1 : ℝ) < 2)
  have hband : |(B : ℝ)| * (1 / 2 ^ L) < g := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hg).mp hL]
  let c : ℕ := if 0 < B then 1 else 0
  have hr : ∀ M, ∃ n, ∀ j < M, rokickiDigit (n + j) = c := by
    by_cases hpos : 0 < B
    · simpa [c, hpos] using h₁.exists_forall_lt_rokickiDigit_eq (fun _ ↦ rokickiDigit_eq_one_iff)
    · simpa [c, hpos] using h₀.exists_forall_lt_rokickiDigit_eq (fun _ ↦ rokickiDigit_eq_zero_iff)
  obtain ⟨i, l, hil, hr⟩ := aligned_run hr (by omega : 0 < k) v L
  obtain ⟨z, hz⟩ := lattice_identity hk hil hrel
  let x := binaryTail rokickiDigit i
  let y := expansionTail b rokickiDigit l
  change (B : ℝ) * x - m * y = z at hz
  have hxy : x ∈ Set.Ioo (0 : ℝ) 1 := binaryTail_rokickiDigit_mem_Ioo _
  have hy := tail_bounds hb l
  have hy₀ : 0 ≤ (m : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy.1
  have hy₁ : (m : ℝ) * y ≤ 1 - g := by
    simpa [g, y, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  by_cases hpos : 0 < B
  · have hpos' : (0 : ℝ) < B := by exact_mod_cast hpos
    have hx := one_sub_one_div_two_pow_le_binaryTail rokickiDigit_le_one
      (by simpa [c, hpos] using hr : ∀ j < L, rokickiDigit (i + j) = 1)
    have hh : (B : ℝ) * (1 - x) < g := by
      rw [abs_of_pos hpos'] at hband
      exact (mul_le_mul_of_nonneg_left (by change 1 - binaryTail _ _ ≤ _; linarith)
        hpos'.le).trans_lt hband
    have h₁ : B - 1 < z := by exact_mod_cast (show (B : ℝ) - 1 < z by linarith)
    have h₂ : z < B := by
      exact_mod_cast (show (z : ℝ) < B by linarith [mul_pos hpos' (sub_pos.mpr hxy.2)])
    omega
  · have hneg : (B : ℝ) < 0 := by exact_mod_cast (show B < 0 by omega)
    have hx := binaryTail_le_one_div_two_pow rokickiDigit_le_one
      (by simpa [c, hpos] using hr : ∀ j < L, rokickiDigit (i + j) = 0)
    rw [abs_of_neg hneg] at hband
    have hh : -(B : ℝ) * x < g :=
      (mul_le_mul_of_nonneg_left hx (neg_nonneg.mpr hneg.le)).trans_lt hband
    have h₁ : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
    have h₂ : z < 0 := by
      exact_mod_cast (show (z : ℝ) < 0 by linarith [mul_neg_of_neg_of_pos hneg hxy.1])
    omega

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.coefficientBound_of_runs
