/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Diophantine
import research.CrossBaseEighthCoupling

/-! # Shifts and complements of pairs of periodic readings -/

namespace RokickiConstant.CrossBase.Eighth

variable {w u v : ℕ → ℕ} {P : ℕ}

/-- Rotating distinct periodic interior readings cannot identify them. -/
theorem distinct_shift (hP : 0 < P) (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (pw : Function.Periodic w P) (pv : Function.Periodic v P)
    (hi : ∀ i, binaryTail w i ∈ Set.Ioo 0 1) (hj : ∀ i, binaryTail v i ∈ Set.Ioo 0 1)
    (hne : binaryTail w 0 ≠ binaryTail v 0) (i : ℕ) :
    binaryTail w i ≠ binaryTail v i := by
  intro he
  have he' (n : ℕ) : binaryTail w (i + n) = binaryTail v (i + n) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [← Nat.add_assoc, binaryTail_succ hw, binaryTail_succ hv, ih]
      have h₁ := hi (i + n + 1)
      have h₂ := hj (i + n + 1)
      rw [binaryTail_succ hw, ih] at h₁
      rw [binaryTail_succ hv] at h₂
      have h₃ : w (i + n) < v (i + n) + 1 := by
        exact_mod_cast (show (w (i + n) : ℝ) < v (i + n) + 1 by linarith [h₁.1, h₂.2])
      have h₄ : v (i + n) < w (i + n) + 1 := by
        exact_mod_cast (show (v (i + n) : ℝ) < w (i + n) + 1 by linarith [h₁.2, h₂.1])
      rw [show w (i + n) = v (i + n) by omega]
  have rot {d : ℕ → ℕ} (hd : Function.Periodic d P) :
      binaryTail d (i + (i * P - i)) = binaryTail d 0 := by
    have ht : i ≤ i * P := Nat.le_mul_of_pos_right i hP
    apply tsum_congr
    intro j
    rw [Nat.add_sub_of_le ht, add_comm (i * P), zero_add,
      show d (j + i * P) = d j by simpa using (hd.nat_mul i) j]
  exact hne ((rot pw).symm.trans ((he' _).trans (rot pv)))

/-- A signed digit period transfers to the order of the two tails. -/
theorem lower_period (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hp : Function.Periodic (fun j ↦ (v j : ℤ) - u j) P) :
    Function.Periodic (lower u v) P := by
  intro i
  have he : binaryTail v (i + P) - binaryTail u (i + P) =
      binaryTail v i - binaryTail u i := by
    unfold binaryTail
    rw [← (summable_binaryTail hv _).tsum_sub (summable_binaryTail hu _),
      ← (summable_binaryTail hv _).tsum_sub (summable_binaryTail hu _)]
    apply tsum_congr
    intro j
    rw [← sub_div, ← sub_div, add_right_comm i P j]
    congr 1
    exact_mod_cast hp (i + j)
  apply Bool.eq_iff_iff.mpr
  simp only [lower, decide_eq_true_eq]
  constructor <;> intro <;> linarith

/-- Bitwise complement. -/
def invert (v : ℕ → ℕ) (i : ℕ) : ℕ := 1 - v i

theorem invert_bound (v : ℕ → ℕ) (i : ℕ) : invert v i ≤ 1 := Nat.sub_le 1 _

theorem invert_period (pv : Function.Periodic v P) : Function.Periodic (invert v) P := by
  intro j
  rw [invert, invert, pv]

theorem invert_digits (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hp : Function.Periodic (fun j ↦ (v j : ℤ) - u j) P) :
    Function.Periodic (fun j ↦ (invert v j : ℤ) - invert u j) P := by
  intro i
  dsimp [invert]
  rw [Int.ofNat_sub (hv _), Int.ofNat_sub (hu _), Int.ofNat_sub (hv _), Int.ofNat_sub (hu _)]
  have h := hp i
  dsimp only at h
  omega

theorem invert_binary (hu : ∀ i, u i ≤ 1) : binaryTail (invert u) 0 = 1 - binaryTail u 0 := by
  exact eq_sub_of_add_eq' (binaryTail_add_binaryTail_one_sub hu 0)

theorem invert_sparse (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1) :
    expansionTail 4 (invert v) 0 - expansionTail 4 (invert u) 0 =
      -(expansionTail 4 v 0 - expansionTail 4 u 0) := by
  have hs {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) :=
    summable_expansionTail (by decide : 2 ≤ 4) (fun j ↦ (hd j).trans_lt (by decide : 1 < 4)) 0
  unfold expansionTail
  rw [neg_sub, ← (hs (invert_bound v)).tsum_sub (hs (invert_bound u)),
    ← (hs hu).tsum_sub (hs hv)]
  apply tsum_congr
  intro i
  simp only [invert, Nat.cast_sub (hu _), Nat.cast_sub (hv _)]
  ring

end RokickiConstant.CrossBase.Eighth
