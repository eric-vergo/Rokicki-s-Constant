/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFifteenths

/-! # The full subsum interval and an isolated alternating representation -/

namespace RokickiConstant.CrossBase

/-- Every number between zero and `8 / 3` is represented by the difference of
three times the binary reading and the base-four reading of some zero-one word. -/
def fullDifferenceInterval : Prop := ∀ x ∈ Set.Icc (0 : ℝ) (8 / 3), ∃ d : ℕ → ℕ,
  (∀ j, d j ≤ 1) ∧ 3 * binaryTail d 0 - expansionTail 4 d 0 = x

private noncomputable def greedyDigit (x a : ℝ) : ℕ := if x ≤ a then 0 else 1

private theorem greedyDigit_cases (x a : ℝ) :
    (x ≤ a ∧ greedyDigit x a = 0) ∨ (a < x ∧ greedyDigit x a = 1) := by
  by_cases h : x ≤ a
  · exact Or.inl ⟨h, by simp [greedyDigit, h]⟩
  · exact Or.inr ⟨lt_of_not_ge h, by simp [greedyDigit, h]⟩

/-- A greedy residual stays in the remaining interval at every digit and uniquely
determines the desired value once the digits are chosen. -/
theorem fullDifferenceInterval_proof : fullDifferenceInterval := by
  classical
  intro x hx
  let q (n : ℕ) : ℝ := (1 / 2) ^ n
  let a (n : ℕ) : ℝ := 3 / 2 - q n / 4
  let R : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) x
    (fun n y ↦ 2 * y - greedyDigit y (a n) * (2 * a n))
  let d (n : ℕ) := greedyDigit (R n) (a n)
  have hd (n : ℕ) : d n ≤ 1 := by
    rcases greedyDigit_cases (R n) (a n) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [d, h]
  have hq (n : ℕ) : q n ∈ Set.Icc 0 1 :=
    ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hq' (n : ℕ) : q (n + 1) = q n / 2 := by simp [q, pow_succ, div_eq_mul_inv, mul_comm]
  have hstep (n : ℕ) : R (n + 1) = 2 * R n - (d n : ℝ) * (2 * a n) := rfl
  have hbound (n : ℕ) : R n ∈ Set.Icc 0 (3 - q n / 3) := by
    induction n with
    | zero => norm_num [R, q] at hx ⊢; exact hx
    | succ n ih =>
      rw [hstep, hq']
      rcases greedyDigit_cases (R n) (a n) with ⟨h, he⟩ | ⟨h, he⟩
      · change d n = 0 at he
        rw [he]; push_cast; dsimp [a] at h
        constructor <;> linarith [ih.1, (hq n).1]
      · change d n = 1 at he
        rw [he]; push_cast; dsimp [a] at *
        constructor <;> linarith [ih.2]
  let E (n : ℕ) := 3 * binaryTail d n - q n * expansionTail 4 d n
  have hE (n : ℕ) : E (n + 1) = 2 * E n - d n * (2 * a n) := by
    dsimp [E, a]
    rw [binaryTail_succ hd, expansionTail_succ (by decide : 2 ≤ 4)
      (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)), hq']
    push_cast
    ring
  have hdiff (n : ℕ) : E n - R n = 2 ^ n * (E 0 - R 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [hE, hstep, pow_succ]; linear_combination 2 * ih
  have hsmall (n : ℕ) : |E n - R n| ≤ 4 := by
    have hX := binaryTail_mem_Icc hd n
    have hY := expansionTail_mem_Icc (by decide : 2 ≤ 4)
      (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)) n
    have hqY := mul_nonneg (hq n).1 hY.1
    have hqY' : q n * expansionTail 4 d n ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hq n).2 hY.1).trans (by simpa using hY.2)
    dsimp [E]
    rw [abs_le]
    constructor <;> linarith [(hbound n).1, (hbound n).2, (hq n).1, hX.1, hX.2]
  suffices he : E 0 = R 0 by exact ⟨d, hd, by simpa [E, R, q] using he⟩
  apply Classical.byContradiction
  intro he
  have he' : 0 < |E 0 - R 0| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / |E 0 - R 0|) (by norm_num : (1 : ℝ) < 2)
  have hh := hsmall n
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n)] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ he').mp hn)

/-- The alternating word is the unique binary representation of its signed
combination, for either starting digit and for either sign of the sparse reading. -/
theorem eq_alternating_of_signed_eq {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (p : ℕ) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (he : 3 * binaryTail d 0 + s * expansionTail 4 d 0 =
      3 * binaryTail (fun j ↦ (p + j) % 2) 0 + s * expansionTail 4 (fun j ↦ (p + j) % 2) 0) :
    d = fun j ↦ (p + j) % 2 := by
  let w (j : ℕ) := (p + j) % 2
  have hw (j : ℕ) : w j ≤ 1 := by dsimp [w]; omega
  have hW (n : ℕ) : 3 * binaryTail w n = 1 + w n := by
    have hp : binaryTail w (n + 2) = binaryTail w n := by
      apply tsum_congr
      intro i
      have hh : w (n + 2 + i) = w (n + i) := by dsimp [w]; omega
      rw [hh]
    have hsum : (w (n + 1) : ℝ) + w n = 1 := by
      exact_mod_cast (show w (n + 1) + w n = 1 by dsimp [w]; omega)
    have h' := binaryTail_succ hw (n + 1)
    have h'' := binaryTail_succ hw n
    rw [show n + 1 + 1 = n + 2 by omega, hp] at h'
    linarith
  let P (n : ℕ) := 3 * (2 : ℝ) ^ n * (binaryTail d n - binaryTail w n) =
    (s : ℝ) * (expansionTail 4 w n - expansionTail 4 d n)
  have hhead {n : ℕ} (h : P n) : d n = w n := by
    have hyD := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd n
    have hyW := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hw n
    norm_num at hyD hyW
    have hdiff : |expansionTail 4 w n - expansionTail 4 d n| ≤ 1 / 3 :=
      abs_le.mpr ⟨by linarith [hyD.1, hyD.2, hyW.1, hyW.2],
        by linarith [hyD.1, hyD.2, hyW.1, hyW.2]⟩
    have hclose : 3 * |binaryTail d n - binaryTail w n| ≤ 1 / 3 := by
      change 3 * (2 : ℝ) ^ n * _ = _ at h
      have ha := congrArg abs h
      have hs' : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
      simp only [abs_mul, abs_of_pos (by norm_num : 0 < (3 : ℝ)),
        abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n), hs', one_mul] at ha
      have hg := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) (abs_nonneg (binaryTail d n - binaryTail w n))
      nlinarith
    have hD := binaryTail_succ hd n
    have hB := binaryTail_mem_Icc hd (n + 1)
    have hA := hW n
    have hdn := hd n
    have hwn := hw n
    interval_cases hd' : d n <;> interval_cases hw' : w n <;> norm_num [hd', hw'] at hD hA ⊢ <;>
      linarith [hB.1, hB.2, le_abs_self (binaryTail d n - binaryTail w n),
        neg_abs_le (binaryTail d n - binaryTail w n)]
  have hall (n : ℕ) : P n := by
    induction n with
    | zero =>
      change 3 * 2 ^ 0 * (binaryTail d 0 - binaryTail w 0) = _
      change 3 * binaryTail d 0 + s * expansionTail 4 d 0 = 3 * binaryTail w 0 + s * _ at he
      linear_combination he
    | succ n ih =>
      have heq := hhead ih
      dsimp [P] at *
      rw [pow_succ, binaryTail_succ hd, binaryTail_succ hw,
        expansionTail_succ (by decide : 2 ≤ 4) (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)),
        expansionTail_succ (by decide : 2 ≤ 4) (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)), heq]
      push_cast
      linear_combination 4 * ih
  exact funext fun n ↦ hhead (hall n)

/-- At the surviving rational offset `14/15`, the difference has exactly one
binary-word representation. It has no consecutive zero digits. -/
theorem difference_eq_fourteen_fifteenths_iff {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) :
    3 * binaryTail d 0 - expansionTail 4 d 0 = 14 / 15 ↔ d = fun j ↦ j % 2 := by
  obtain ⟨_, halt, _⟩ := fifteenths_alternating_example
  constructor
  · intro h
    simpa using eq_alternating_of_signed_eq hd 0 (s := -1) (.inr rfl) (by
      simpa [sub_eq_add_neg] using h.trans halt.symm)
  · rintro rfl
    exact halt

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.fullDifferenceInterval_proof

#print axioms RokickiConstant.CrossBase.difference_eq_fourteen_fifteenths_iff
