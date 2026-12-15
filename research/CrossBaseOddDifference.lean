/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseHalfPeriod

/-! # A signed sparse difference on an odd binary period grid vanishes -/

namespace RokickiConstant.CrossBase.CoprimeGrid

/-- Binary period grid, including all integer translates. -/
def GridAt (L : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, ((2 : ℝ) ^ L - 1) * x = a

/-- An odd grid period permits cancellation of the coefficient three. -/
theorem grid_eq_zero {L : ℕ} (hL : Odd L) {x : ℝ} (hg : GridAt L x)
    (hi : x ∈ Set.Ioo (-1) 1) {n : ℤ} (hn : 3 * x = n) : x = 0 := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨m, hm⟩ := congr_of_coprime_mul (odd_coprime hL) (x := x) (y := 0)
    ⟨a, by rw [Nat.cast_sub Nat.one_le_two_pow]; simpa using ha⟩ ⟨0, by simp⟩
    ⟨n, by simpa using hn⟩
  rw [sub_zero] at hm
  have h₁ : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hi.1])
  have h₂ : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hi.2])
  simpa [show m = 0 by omega] using hm

private theorem short_orbit {L : ℕ} (hL : Odd L) {f : ℕ → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (-(1 / 3)) (1 / 3))
    (hs : ∀ i, IntCongr (4 * f i) (f (i + 1))) (hg : GridAt L (f 0)) : f 0 = 0 := by
  have hshift (i j : ℕ) : IntCongr (4 ^ j * f i) (f (i + j)) := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨n, hn⟩ := hs (i + j)
      refine ⟨4 * k + n, ?_⟩
      rw [pow_succ, ← Nat.add_assoc]
      push_cast
      linear_combination 4 * hk + hn
  have hall (i : ℕ) : GridAt L (f i) := by
    obtain ⟨n, hn⟩ := hshift 0 i
    rw [zero_add] at hn
    obtain ⟨m, hm⟩ := hg
    refine ⟨4 ^ i * m - (2 ^ L - 1) * n, ?_⟩
    push_cast
    linear_combination 4 ^ i * hm - (2 ^ L - 1) * hn
  obtain ⟨k, hk⟩ := hL
  have hL' : Odd L := ⟨k, hk⟩
  have hd (i : ℕ) : f (i + (k + 1)) = 2 * f i := by
    obtain ⟨n, hn⟩ := hshift i (k + 1)
    obtain ⟨m, hm⟩ := hall i
    have he : (4 : ℝ) ^ (k + 1) = 2 * 2 ^ L := by
      rw [hk, pow_succ, pow_succ, pow_mul]
      norm_num
      ring
    rw [he] at hn
    let r := n - 2 * m
    have hr : 2 * f i - f (i + (k + 1)) = r := by
      dsimp [r]
      push_cast
      linear_combination hn - 2 * hm
    have ha := hf i
    have hb := hf (i + (k + 1))
    have h₁ : -1 ≤ r := by exact_mod_cast (show (-1 : ℝ) ≤ r by linarith [ha.1, hb.2])
    have h₂ : r ≤ 1 := by exact_mod_cast (show (r : ℝ) ≤ 1 by linarith [ha.2, hb.1])
    have hlt : f i ∈ Set.Ioo (-1) 1 := by constructor <;> linarith [ha.1, ha.2]
    rcases (show r = -1 ∨ r = 0 ∨ r = 1 by omega) with h | h | h
    · have heq : 3 * f i = (r : ℝ) := by rw [h] at hr ⊢; norm_num at hr ⊢; linarith [ha.1, hb.2]
      have := grid_eq_zero hL' (hall i) hlt heq
      rw [h] at hr
      norm_num at hr
      linarith [hb.2]
    · rw [h, Int.cast_zero] at hr
      linarith
    · have heq : 3 * f i = (r : ℝ) := by rw [h] at hr ⊢; norm_num at hr ⊢; linarith [ha.2, hb.1]
      have := grid_eq_zero hL' (hall i) hlt heq
      rw [h] at hr
      norm_num at hr
      linarith [hb.1]
  have hd' (j : ℕ) : f (j * (k + 1)) = 2 ^ j * f 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, hd, ih, pow_succ]; ring
  by_contra h
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((1 / 3) / |f 0|) (by norm_num : (1 : ℝ) < 2)
  have ht := (div_lt_iff₀ (abs_pos.mpr h)).mp hj
  have hb := abs_le.mpr (show -(1 / 3) ≤ f (j * (k + 1)) ∧ f (j * (k + 1)) ≤ 1 / 3 from hf _)
  rw [hd', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at hb
  exact ht.not_ge hb

/-- On the binary grid of any odd period, no two distinct sparse readings
can have a difference on that grid. -/
theorem sparse_difference_zero {L : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1) (hL : Odd L)
    (hg : GridAt L (expansionTail 4 u 0 - expansionTail 4 v 0)) :
    expansionTail 4 u 0 = expansionTail 4 v 0 := by
  apply sub_eq_zero.mp
  refine short_orbit hL (f := fun i ↦ expansionTail 4 u i - expansionTail 4 v i) ?_ ?_ hg
  · intro i
    have ha := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hu i
    have hb := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hv i
    norm_num at ha hb
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro i
    refine ⟨(u i : ℤ) - v i, ?_⟩
    rw [expansionTail_succ (by decide) (fun j ↦ (hu j).trans_lt (by decide : 1 < 4)),
      expansionTail_succ (by decide) (fun j ↦ (hv j).trans_lt (by decide : 1 < 4))]
    push_cast
    ring

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.sparse_difference_zero
