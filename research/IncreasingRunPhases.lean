/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBasePowerReadings
import RokickiConstant.General.TwoSquares
import Mathlib.RingTheory.Localization.Module
import research.IncreasingRunWords

/-! # Two absolute-index run starts in the increasing-run model -/

namespace RokickiConstant.IncreasingRun

/-- The run of ones beginning at j² (j > 0) starts immediately after a zero. -/
private theorem digit_before_square (j : ℕ) : digit ((j + 1) * (j + 1) - 1) = 0 := by
  rw [show (j + 1) * (j + 1) - 1 = j * (j + 1) + j by
    simp [Nat.add_mul]]
  exact digit_zero_run le_rfl

/-- Runs of ones start in each square residue s² modulo k, including classes zero and one. -/
theorem recurrentRunStart_square (k s : ℕ) (hk : 0 < k) :
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k (s * s % k) := by
  intro L N
  let j := k * (max L N + 1) + s
  have hmul : max L N + 1 ≤ k * (max L N + 1) := Nat.le_mul_of_pos_left _ hk
  have hj : 0 < j := by dsimp [j]; omega
  have hL : L ≤ j := by dsimp [j]; omega
  have hN : N < j := by dsimp [j]; omega
  refine ⟨j * j, hN.trans_le (Nat.le_mul_of_pos_left _ hj), ?_, ?_, ?_⟩
  · simp [j, Nat.mul_mod]
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h₁ := digit_before_square a
    have h₂ := digit_one_run (i := 0) (j := a + 1) (by omega)
    simp only [Nat.add_zero] at h₂
    change (digit (j * j - 1)).val ≠ (digit (j * j)).val
    rw [ha]
    change (digit ((a + 1) * (a + 1) - 1)).val ≠ (digit ((a + 1) * (a + 1))).val
    rw [h₁, h₂]
    decide
  · intro i hi
    have h₁ := digit_one_run (i := 0) (j := j) hj
    simp only [Nat.add_zero] at h₁
    change (digit (j * j + i)).val = (digit (j * j)).val
    rw [h₁, digit_one_run (hi.trans_le hL)]

/-- Every k ≥ 2 has distinct genuine run-start phases zero and one. -/
theorem recurrentRunStart_zero_one {k : ℕ} (hk : 2 ≤ k) :
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k 0 ∧
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k 1 := by
  constructor
  · simpa using recurrentRunStart_square k 0 (by omega)
  · simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using recurrentRunStart_square k 1 (by omega)

/-- Any two distinct positive power-of-two readings of the increasing-run word,
together with one, are rationally independent. -/
theorem linearIndependent_power_readings {a k : ℕ} (ha : 0 < a) (hak : a < k) :
    let d := fun n ↦ (digit n).val
    LinearIndependent ℚ ![(1 : ℝ), expansionTail (2 ^ a) d 0, expansionTail (2 ^ k) d 0] := by
  have hk : 2 ≤ k := by omega
  let d := fun n ↦ (digit n).val
  have hd (n) : d n ≤ 1 := by have := (digit n).isLt; dsimp [d]; omega
  have hper (p : ℕ) (hp : 0 < p) : ¬ Function.EventuallyPeriodic d p := by
    apply Function.not_eventuallyPeriodic_of_runs (v := 1) _ _ hp
    · intro L N
      let j := max L N + 1
      have hj : 0 < j := by dsimp [j]; omega
      refine ⟨j * j, ?_, fun i hi ↦ ?_⟩
      · exact (show N ≤ j by dsimp [j]; omega).trans (Nat.le_mul_of_pos_left _ hj)
      · exact congrArg Fin.val (digit_one_run (j := j) (by dsimp [j]; omega : i < j))
    · intro N
      refine ⟨N * (N + 1), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
      have hz := digit_zero_run (j := N) (i := 0) (by omega)
      simp only [Nat.add_zero] at hz
      change (digit (N * (N + 1))).val ≠ 1
      rw [hz]
      decide
  have hb : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
  have ha₂ : 2 ≤ 2 ^ a := Nat.le_self_pow ha.ne' _
  have hx : Irrational (expansionTail (2 ^ a) d 0) := by
    rw [expansionTail_zero]
    exact irrational_tsum_div_pow ha₂ (fun n ↦ (hd n).trans_lt ha₂) hper
  have hy : Irrational (expansionTail (2 ^ k) d 0) := by
    rw [expansionTail_zero]
    exact irrational_tsum_div_pow hb (fun n ↦ (hd n).trans_lt hb) hper
  have phases := recurrentRunStart_zero_one hk
  change LinearIndependent ℚ ![(1 : ℝ), expansionTail (2 ^ a) d 0, expansionTail (2 ^ k) d 0]
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zsmul_eq_mul, mul_one] at hg
  have h₁ : g 1 = 0 := by
    by_contra h₁
    by_cases h₂ : g 2 = 0
    · apply hx
      refine ⟨-(g 0 : ℚ) / g 1, ?_⟩
      push_cast
      apply (div_eq_iff (by exact_mod_cast h₁ : (g 1 : ℝ) ≠ 0)).2
      rw [h₂, Int.cast_zero, zero_mul, add_zero] at hg
      linarith
    · apply CrossBase.ne_power_readings_of_distinct_recurrentRunStart hd hd ha hk
        (show (a * 0) % k ≠ (a * 1) % k by simp [Nat.mod_eq_of_lt hak, ha.ne])
        phases.1 phases.2 (g 1) (-(g 2)) h₁ (neg_ne_zero.mpr h₂) (-(g 0 : ℚ))
      push_cast
      linarith
  rw [h₁, Int.cast_zero, zero_mul, add_zero] at hg
  have h₂ : g 2 = 0 := by
    by_contra h₂
    apply hy
    refine ⟨-(g 0 : ℚ) / g 2, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast h₂ : (g 2 : ℝ) ≠ 0)).2
    linarith
  have h₀ : g 0 = 0 := by simpa [h₂] using hg
  intro i
  fin_cases i <;> assumption

/-- Specialization with the ordinary binary reading first. -/
theorem linearIndependent_readings {k : ℕ} (hk : 2 ≤ k) :
    let d := fun n ↦ (digit n).val
    LinearIndependent ℚ ![(1 : ℝ), binaryTail d 0, expansionTail (2 ^ k) d 0] := by
  simpa [binaryTail, expansionTail] using
    (linearIndependent_power_readings (a := 1) (k := k) (by decide) (by omega))

end RokickiConstant.IncreasingRun
#print axioms RokickiConstant.IncreasingRun.linearIndependent_power_readings
#print axioms RokickiConstant.IncreasingRun.recurrentRunStart_zero_one

#print axioms RokickiConstant.IncreasingRun.linearIndependent_readings
