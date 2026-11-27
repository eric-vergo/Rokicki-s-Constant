/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Decoding
import Mathlib.Analysis.Real.OfDigits

/-! # Periodic digit words for sparse grid points -/

open Function Real

namespace RokickiConstant.CrossBase

/-- Any limit of base-`b` tails with digits zero and one has a base-`b` expansion
with those same allowed digits. -/
theorem exists_sparseWord_of_mem_closure {b : ℕ} (hb : 2 ≤ b)
    {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {I : Set ℕ} {y : ℝ}
    (hy : y ∈ closure (expansionTail b d '' I)) :
    ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ expansionTail b w 0 = y := by
  let lift (w : ℕ → Fin 2) (j : ℕ) : Fin b := ⟨w j, (w j).isLt.trans_le hb⟩
  have hc : Continuous (fun w : ℕ → Fin 2 ↦ ofDigits (lift w)) := by
    apply continuous_ofDigits.comp
    exact continuous_pi fun j ↦ (continuous_of_discreteTopology (f := fun t : Fin 2 ↦
      (⟨t, t.isLt.trans_le hb⟩ : Fin b))).comp (continuous_apply j)
  have heval (w : ℕ → Fin 2) : ofDigits (lift w) = expansionTail b (fun j ↦ (w j).val) 0 := by
    simp [ofDigits, ofDigitsTerm, lift, expansionTail, div_eq_mul_inv]
  have hsub : expansionTail b d '' I ⊆ Set.range (fun w : ℕ → Fin 2 ↦ ofDigits (lift w)) := by
    rintro _ ⟨i, -, rfl⟩
    let w (j : ℕ) : Fin 2 := ⟨d (i + j), Nat.lt_succ_of_le (hd _)⟩
    exact ⟨w, by simpa [w, expansionTail] using heval w⟩
  have hclosed := (isCompact_range hc).isClosed
  obtain ⟨w, hw⟩ := (closure_minimal hsub hclosed) hy
  exact ⟨fun j ↦ (w j).val, fun j ↦ Nat.le_of_lt_succ (w j).isLt, (heval w).symm.trans hw⟩

/-- A sparse word whose value lies on the grid of denominator `b ^ H - 1` is periodic
with period `H`. -/
theorem sparseWord_periodic_of_grid {b H : ℕ} (hb : 3 ≤ b) (hH : 0 < H)
    {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1) {z : ℤ}
    (hy : ((b : ℝ) ^ H - 1) * expansionTail b w 0 = z) : Periodic w H := by
  have hw' : ∀ j, w j < b := fun j ↦ (hw j).trans_lt (by omega)
  have hT (j : ℕ) : expansionTail b w j ∈ Set.Ico 0 1 := by
    have h := expansionTail_mem_Icc (by omega : 2 ≤ b) hw' j
    refine ⟨h.1, lt_of_le_of_ne h.2 fun h' ↦ ?_⟩
    have hh := (expansionTail_eq_one_iff (by omega : 2 ≤ b) hw').mp h' 0
    have := hw (j + 0)
    omega
  let P : ℤ := ∑ j ∈ Finset.range H, (w j : ℤ) * (b : ℤ) ^ (H - 1 - j)
  have hpow := pow_mul_tsum_sub_expansionTail (by omega : 2 ≤ b) hw' H
  rw [← expansionTail_zero] at hpow
  have hP : (P : ℝ) = ∑ j ∈ Finset.range H, (w j : ℝ) * (b : ℝ) ^ (H - 1 - j) := by
    simp [P]
  have hdiff : expansionTail b w H - expansionTail b w 0 = (z - P : ℤ) := by
    push_cast
    linarith
  have hlt : ((z - P : ℤ) : ℝ) < 1 := by rw [← hdiff]; linarith [(hT H).2, (hT 0).1]
  have hgt : (-1 : ℝ) < ((z - P : ℤ) : ℝ) := by rw [← hdiff]; linarith [(hT 0).2, (hT H).1]
  have hzP : z - P = 0 := by
    have hlt' : z - P < 1 := by exact_mod_cast hlt
    have hgt' : -1 < z - P := by exact_mod_cast hgt
    omega
  have htail (j : ℕ) : expansionTail b w j = expansionTail b w (j + H) := by
    induction j with
    | zero => rw [hzP, Int.cast_zero, sub_eq_zero] at hdiff; simpa using hdiff.symm
    | succ j ih =>
      rw [show j + 1 + H = j + H + 1 by omega]
      exact expansionTail_succ_eq_of_expansionTail_eq (by omega) hw' (by omega) ih
  intro j
  exact (apply_eq_of_expansionTail_eq (by omega) hw' (by omega) (htail j)).symm

/-- The binary reading of a periodic word lies on the corresponding binary grid. -/
theorem binaryTail_grid_of_periodic {H : ℕ} {w : ℕ → ℕ} (hw : ∀ j, w j ≤ 1)
    (hp : Periodic w H) : ∃ a : ℕ, ((2 : ℝ) ^ H - 1) * binaryTail w 0 = a := by
  have htail : binaryTail w H = binaryTail w 0 := by
    unfold binaryTail
    refine tsum_congr fun j ↦ ?_
    rw [Nat.zero_add, Nat.add_comm H j, hp j]
  have hpow := two_pow_mul_tsum_sub_binaryTail hw H
  rw [← binaryTail_zero, htail] at hpow
  refine ⟨∑ j ∈ Finset.range H, w j * 2 ^ (H - 1 - j), ?_⟩
  push_cast
  linarith

/-- A sparse grid point in the closure of a family of tails is coded by a periodic word
whose binary reading also lies on the corresponding grid. -/
theorem exists_periodic_sparseWord_of_grid {b H : ℕ} (hb : 3 ≤ b) (hH : 0 < H)
    {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {I : Set ℕ} {y : ℝ} {z : ℤ}
    (hy : y ∈ closure (expansionTail b d '' I)) (hz : ((b : ℝ) ^ H - 1) * y = z) :
    ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Periodic w H ∧ expansionTail b w 0 = y ∧
      ∃ a : ℕ, ((2 : ℝ) ^ H - 1) * binaryTail w 0 = a := by
  obtain ⟨w, hw, hwy⟩ := exists_sparseWord_of_mem_closure (by omega) hd hy
  have hp := sparseWord_periodic_of_grid hb hH hw (hwy ▸ hz)
  exact ⟨w, hw, hp, hwy, binaryTail_grid_of_periodic hw hp⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.exists_periodic_sparseWord_of_grid
