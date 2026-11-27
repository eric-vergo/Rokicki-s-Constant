/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseIrrationalityTargets

/-! # Transferring unit slopes to dyadic slopes by shifting digits -/

open Function Real

namespace RokickiConstant.CrossBase

/-- Both signed slopes are irrational when the exponent of two is an integer multiple
of the gap between the binary and sparse place-value exponents. -/
def shiftedSlopeIrrationality : Prop :=
  ∀ (d : ℕ → ℕ) (k : ℕ), 2 ≤ k → (∀ j, d j ≤ 1) →
    (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 1) →
    ∀ v : ℤ, (↑(k - 1) : ℤ) ∣ v →
      Irrational (binaryTail d 0 + (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0) ∧
      Irrational (binaryTail d 0 - (2 : ℝ) ^ v * expansionTail (2 ^ k) d 0)

/-- Both signed readings at a fixed sparse multiplier for every word with long runs. -/
def fixedSlopeIrrationality (k m : ℕ) : Prop :=
  ∀ (d : ℕ → ℕ), (∀ j, d j ≤ 1) →
    (∀ L, ∃ n, ∀ j < L, d (n + j) = 0) → (∀ L, ∃ n, ∀ j < L, d (n + j) = 1) →
      Irrational (binaryTail d 0 + (m : ℝ) * expansionTail (2 ^ k) d 0) ∧
      Irrational (binaryTail d 0 - (m : ℝ) * expansionTail (2 ^ k) d 0)

/-- Long constant runs persist after deleting any finite prefix. -/
theorem runs_shift {d : ℕ → ℕ} {c : ℕ}
    (h : ∀ L, ∃ n, ∀ j < L, d (n + j) = c) (t : ℕ) :
    ∀ L, ∃ n, ∀ j < L, d (t + (n + j)) = c := by
  intro L
  obtain ⟨n, hn⟩ := h (t + L)
  refine ⟨n, fun j hj ↦ ?_⟩
  rw [show t + (n + j) = n + (t + j) by omega]
  exact hn (t + j) (by omega)

private theorem binary_scale_factor {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (((2 : ℕ) ^ k : ℕ) : ℝ) ^ n = 2 ^ n * 2 ^ ((k - 1) * n) := by
  push_cast
  rw [← pow_mul, ← pow_add]
  congr 1
  calc
    k * n = (k - 1 + 1) * n := congrArg (· * n) (by omega)
    _ = n + (k - 1) * n := by rw [Nat.add_mul, one_mul, add_comm]

/-- Long constant runs persist after adding an initial zero prefix. -/
theorem runs_padding {d : ℕ → ℕ} {c : ℕ}
    (h : ∀ L, ∃ i, ∀ j < L, d (i + j) = c) (n : ℕ) (L : ℕ) :
    ∃ i, ∀ j < L, (if n ≤ i + j then d (i + j - n) else 0) = c := by
  obtain ⟨i, hi⟩ := h L
  refine ⟨n + i, fun j hj ↦ ?_⟩
  simp [show n ≤ n + i + j by omega, show n + i + j - n = i + j by omega, hi j hj]

/-- Irrationality on the word after deleting a prefix implies the appropriately scaled
irrationality statement on the original word. -/
theorem irrational_after_shift {d : ℕ → ℕ} {k m : ℕ}
    (hk : 2 ≤ k) (hd : ∀ j, d j ≤ 1) (n : ℕ)
    (h : let f := fun j ↦ d (n + j)
      Irrational (binaryTail f 0 + m * expansionTail (2 ^ k) f 0) ∧
      Irrational (binaryTail f 0 - m * expansionTail (2 ^ k) f 0)) :
    Irrational (binaryTail d 0 + (2 : ℝ) ^ ((k - 1) * n) * (m * expansionTail (2 ^ k) d 0)) ∧
    Irrational (binaryTail d 0 - (2 : ℝ) ^ ((k - 1) * n) * (m * expansionTail (2 ^ k) d 0)) := by
  let b := (2 : ℕ) ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) 2
  have hdb (j : ℕ) : d j < b := (hd j).trans_lt (by omega)
  obtain ⟨hp, hm⟩ := h
  have hx : binaryTail (fun j ↦ d (n + j)) 0 = binaryTail d n := by
    simpa using binaryTail_add_left d n 0
  have hy : expansionTail b (fun j ↦ d (n + j)) 0 = expansionTail b d n := by
    simp [expansionTail]
  change Irrational (_ + (m : ℝ) * expansionTail b _ _) at hp
  change Irrational (_ - (m : ℝ) * expansionTail b _ _) at hm
  rw [hx, hy] at hp hm
  let P : ℤ := ∑ j ∈ Finset.range n, (d j : ℤ) * 2 ^ (n - 1 - j)
  let Q : ℤ := ∑ j ∈ Finset.range n, (d j : ℤ) * (b : ℤ) ^ (n - 1 - j)
  have hx' : 2 ^ n * binaryTail d 0 - binaryTail d n = (P : ℝ) := by
    simpa [P, binaryTail_zero] using two_pow_mul_tsum_sub_binaryTail hd n
  have hy' : (b : ℝ) ^ n * expansionTail b d 0 - expansionTail b d n = (Q : ℝ) := by
    simpa [Q, expansionTail_zero] using pow_mul_tsum_sub_expansionTail hb hdb n
  rw [show (b : ℝ) ^ n = 2 ^ n * 2 ^ ((k - 1) * n) from binary_scale_factor hk n] at hy'
  have hplus := hp.add_intCast (P + (m : ℤ) * Q)
  have hminus := hm.add_intCast (P - (m : ℤ) * Q)
  have hplus' : binaryTail d n + (m : ℝ) * expansionTail b d n + (↑(P + (m : ℤ) * Q) : ℝ) =
      (↑(2 ^ n : ℕ) : ℝ) * (binaryTail d 0 + 2 ^ ((k - 1) * n) * (m * expansionTail b d 0)) := by
    push_cast
    linear_combination -hx' - (m : ℝ) * hy'
  have hminus' : binaryTail d n - (m : ℝ) * expansionTail b d n + (↑(P - (m : ℤ) * Q) : ℝ) =
      (↑(2 ^ n : ℕ) : ℝ) * (binaryTail d 0 - 2 ^ ((k - 1) * n) * (m * expansionTail b d 0)) := by
    push_cast
    linear_combination -hx' + (m : ℝ) * hy'
  rw [hplus'] at hplus
  rw [hminus'] at hminus
  exact ⟨hplus.of_natCast_mul _, hminus.of_natCast_mul _⟩

/-- Irrationality on the word with an initial zero prefix yields the inverse scaling
of the original sparse coefficient. -/
theorem irrational_after_padding {d : ℕ → ℕ} {k m : ℕ}
    (hk : 2 ≤ k) (hd : ∀ j, d j ≤ 1) (n : ℕ)
    (h : let f := fun j ↦ if n ≤ j then d (j - n) else 0
      Irrational (binaryTail f 0 + m * expansionTail (2 ^ k) f 0) ∧
      Irrational (binaryTail f 0 - m * expansionTail (2 ^ k) f 0)) :
    Irrational (binaryTail d 0 + ((2 : ℝ) ^ ((k - 1) * n))⁻¹ * (m * expansionTail (2 ^ k) d 0)) ∧
      Irrational (binaryTail d 0 -
        ((2 : ℝ) ^ ((k - 1) * n))⁻¹ * (m * expansionTail (2 ^ k) d 0)) := by
  let b := (2 : ℕ) ^ k
  let f (j : ℕ) := if n ≤ j then d (j - n) else 0
  have hf (j : ℕ) : f j ≤ 1 := by
    dsimp [f]
    split <;> first | exact hd _ | omega
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) 2
  have hfb (j : ℕ) : f j < b := (hf j).trans_lt (by omega)
  have hx : binaryTail f n = binaryTail d 0 := by
    simp [binaryTail, f]
  have hy : expansionTail b f n = expansionTail b d 0 := by
    simp [expansionTail, f]
  have hpref (r : ℝ) : ∑ j ∈ Finset.range n, (f j : ℝ) * r ^ (n - 1 - j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : ¬ n ≤ j := Nat.not_le.mpr (Finset.mem_range.mp hj)
    simp [f, hj']
  have hX := two_pow_mul_tsum_sub_binaryTail hf n
  rw [← binaryTail_zero, hx, hpref, sub_eq_zero] at hX
  have hY := pow_mul_tsum_sub_expansionTail hb hfb n
  rw [← expansionTail_zero, hy, hpref, sub_eq_zero, binary_scale_factor hk n] at hY
  have hY' : 2 ^ n * expansionTail b f 0 =
      ((2 : ℝ) ^ ((k - 1) * n))⁻¹ * expansionTail b d 0 := by
    apply (eq_inv_mul_iff_mul_eq₀ (by positivity : (2 : ℝ) ^ ((k - 1) * n) ≠ 0)).mpr
    linear_combination hY
  obtain ⟨hp, hm⟩ := h
  change Irrational (_ + (m : ℝ) * expansionTail b _ _) at hp
  change Irrational (_ - (m : ℝ) * expansionTail b _ _) at hm
  have hn : (2 ^ n : ℕ) ≠ 0 := by positivity
  have hp' := hp.natCast_mul hn
  have hm' := hm.natCast_mul hn
  push_cast at hp' hm'
  have hYm : 2 ^ n * ((m : ℝ) * expansionTail b f 0) =
      ((2 : ℝ) ^ ((k - 1) * n))⁻¹ * (m * expansionTail b d 0) := by
    linear_combination (m : ℝ) * hY'
  rw [mul_add, hX, hYm] at hp'
  rw [mul_sub, hX, hYm] at hm'
  exact ⟨hp', hm'⟩

/-- Removing digits proves the positive exponents, and prepending zeros proves the negative
exponents. Both operations preserve arbitrarily long runs of both digits. -/
theorem shiftedSlopeIrrationality_of_fixed {k m : ℕ} (hk : 2 ≤ k)
    (h : fixedSlopeIrrationality k m)
    {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0)
    (h₁ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 1) {v : ℤ} (hv : (↑(k - 1) : ℤ) ∣ v) :
    Irrational (binaryTail d 0 + (2 : ℝ) ^ v * (m * expansionTail (2 ^ k) d 0)) ∧
    Irrational (binaryTail d 0 - (2 : ℝ) ^ v * (m * expansionTail (2 ^ k) d 0)) := by
  obtain ⟨t, rfl⟩ := hv
  cases t with
  | ofNat n =>
    have he : (↑(k - 1) : ℤ) * Int.ofNat n = ↑((k - 1) * n) := by
      change (↑(k - 1) : ℤ) * ↑n = ↑((k - 1) * n)
      push_cast
      rfl
    rw [he, zpow_natCast]
    exact irrational_after_shift hk hd n (h _ (fun j ↦ hd _) (runs_shift h₀ n) (runs_shift h₁ n))
  | negSucc n =>
    have he : (↑(k - 1) : ℤ) * Int.negSucc n = -(↑((k - 1) * (n + 1)) : ℤ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [he, zpow_neg, zpow_natCast]
    apply irrational_after_padding hk hd (n + 1)
    let f (j : ℕ) := if n + 1 ≤ j then d (j - (n + 1)) else 0
    have hf (j : ℕ) : f j ≤ 1 := by dsimp [f]; split <;> first | exact hd _ | omega
    exact h f hf (runs_padding h₀ _) (runs_padding h₁ _)

/-- Slopes from the least nonnegative exponent in each residue class suffice for all
integer exponents, including the negative ones. -/
theorem powerSlopeIrrationality_of_residues
    (h : ∀ k : ℕ, 2 ≤ k → ∀ r < k - 1, fixedSlopeIrrationality k (2 ^ r)) :
    powerSlopeIrrationality := by
  intro d k hk hd h₀ h₁ v
  let a : ℤ := (k - 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < k - 1)
  let r := (v % a).toNat
  have hrCast : (r : ℤ) = v % a := Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')
  have hr : r < k - 1 := by
    have : (r : ℤ) < (↑(k - 1) : ℤ) := hrCast ▸ Int.emod_lt_of_pos v ha
    exact_mod_cast this
  let t := a * (v / a)
  have hv : v = t + (r : ℤ) := by
    dsimp [t]
    rw [hrCast, add_comm, Int.emod_add_mul_ediv]
  have ht : (↑(k - 1) : ℤ) ∣ t := ⟨v / a, rfl⟩
  have he := shiftedSlopeIrrationality_of_fixed hk (h k hk r hr) hd h₀ h₁ ht
  push_cast at he
  rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_assoc]
  exact he

/-- The unit slope is the fixed multiplier one. -/
theorem shiftedSlopeIrrationality_of_unit (h : unitSlopeIrrationality) :
    shiftedSlopeIrrationality := by
  intro d k hk hd h₀ h₁ v hv
  have hf : fixedSlopeIrrationality k 1 := by
    intro f hfd hr₀ hr₁
    simpa using h f k hk hfd hr₀ hr₁
  simpa using shiftedSlopeIrrationality_of_fixed hk hf hd h₀ h₁ hv

/-- For the odd-prime digits, runs in the two residue classes give the shifted sum and
difference at every integer exponent divisible by `k - 1`. -/
theorem primeShiftedSlopeIrrationality_of_unit (h : unitSlopeIrrationality)
    (h₀ : ConsecutivePrimesRuns 4 1) (h₁ : ConsecutivePrimesRuns 4 3) {k : ℕ} (hk : 2 ≤ k)
    {v : ℤ} (hv : (↑(k - 1) : ℤ) ∣ v) :
    Irrational (rokickiConstant + (2 : ℝ) ^ v * rokickiConstantBase (2 ^ k)) ∧
    Irrational (rokickiConstant - (2 : ℝ) ^ v * rokickiConstantBase (2 ^ k)) := by
  simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using
    shiftedSlopeIrrationality_of_unit h rokickiDigit k hk rokickiDigit_le_one
      (h₀.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_zero_iff)
      (h₁.exists_forall_lt_rokickiDigit_eq fun _ ↦ rokickiDigit_eq_one_iff) v hv

/-- In base four every integer exponent is allowed. -/
theorem primeBaseFourShiftedSlopeIrrationality_of_unit (h : unitSlopeIrrationality)
    (h₀ : ConsecutivePrimesRuns 4 1) (h₁ : ConsecutivePrimesRuns 4 3) (v : ℤ) :
    Irrational (rokickiConstant + (2 : ℝ) ^ v * rokickiConstantBase 4) ∧
    Irrational (rokickiConstant - (2 : ℝ) ^ v * rokickiConstantBase 4) :=
  primeShiftedSlopeIrrationality_of_unit h h₀ h₁ (k := 2) (by decide) (by simp)

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.shiftedSlopeIrrationality_of_fixed
#print axioms RokickiConstant.CrossBase.powerSlopeIrrationality_of_residues
#print axioms RokickiConstant.CrossBase.shiftedSlopeIrrationality_of_unit
#print axioms RokickiConstant.CrossBase.primeShiftedSlopeIrrationality_of_unit
#print axioms RokickiConstant.CrossBase.primeBaseFourShiftedSlopeIrrationality_of_unit
