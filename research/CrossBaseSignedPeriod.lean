/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseHalfPeriodTargets

/-! # Compressing a difference of two sparse readings -/

namespace RokickiConstant.CrossBase

private theorem small_integral_difference {a b : ℝ} (ha : a ∈ Set.Icc (-(1 / 3)) (1 / 3))
    (hb : b ∈ Set.Icc (-(1 / 3)) (1 / 3)) {z : ℤ} (hz : a - b = z) : a = b := by
  have h₁ : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith [ha.1, hb.2])
  have h₂ : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith [ha.2, hb.1])
  simpa [show z = 0 by omega, sub_eq_zero] using hz

/-- A signed base-four difference on the period-`L` grid has periodic digit
differences. The binary readings therefore differ by a binary period-`L` grid point.
Neither word need have period `L`. -/
theorem signedDifferencePeriod {u v : ℕ → ℕ} (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    {L : ℕ} {z : ℤ}
    (hg : ((4 : ℝ) ^ L - 1) * (expansionTail 4 u 0 - expansionTail 4 v 0) = z) :
    Function.Periodic (fun j ↦ (u j : ℤ) - v j) L ∧
      ∃ a : ℤ, ((2 : ℝ) ^ L - 1) * (binaryTail u 0 - binaryTail v 0) = a := by
  let Y (i : ℕ) := expansionTail 4 u i - expansionTail 4 v i
  let P (b : ℕ) (w : ℕ → ℕ) : ℤ := ∑ j ∈ Finset.range L, (w j : ℤ) * b ^ (L - 1 - j)
  have hY (i : ℕ) : Y i ∈ Set.Icc (-(1 / 3)) (1 / 3) := by
    have h := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hu i
    have h' := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hv i
    norm_num at h h'
    dsimp [Y]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  have hshift (w : ℕ → ℕ) (hw : ∀ i, w i ≤ 1) :
      (4 : ℝ) ^ L * expansionTail 4 w 0 = P 4 w + expansionTail 4 w L := by
    have h := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
      (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)) L
    rw [← expansionTail_zero] at h
    simpa [P] using sub_eq_iff_eq_add.mp h
  have hs (i : ℕ) : Y (i + 1) = 4 * Y i - ((u i : ℝ) - v i) := by
    dsimp [Y]
    rw [expansionTail_succ (by decide)
      (fun j ↦ (hu j).trans_lt (by decide : 1 < 4)), expansionTail_succ (by decide)
      (fun j ↦ (hv j).trans_lt (by decide : 1 < 4))]
    push_cast
    ring
  have hy (i : ℕ) : Y (i + L) = Y i := by
    induction i with
    | zero =>
      rw [zero_add]
      refine small_integral_difference (hY L) (hY 0) (z := z - P 4 u + P 4 v) ?_
      dsimp [Y]
      push_cast
      linarith [hshift u hu, hshift v hv]
    | succ i ih =>
      rw [show i + 1 + L = i + L + 1 by omega]
      refine small_integral_difference (hY _) (hY _) (z := u i - (v i : ℤ) - (u (i + L) -
        (v (i + L) : ℤ))) ?_
      rw [hs, hs, ih]
      push_cast
      ring
  have hp : Function.Periodic (fun j ↦ (u j : ℤ) - v j) L := by
    intro j
    have h := hy (j + 1)
    rw [show j + 1 + L = j + L + 1 by omega, hs, hs, hy] at h
    exact_mod_cast (show (u (j + L) : ℝ) - v (j + L) = (u j : ℝ) - v j by linarith)
  have hx : binaryTail u L - binaryTail v L = binaryTail u 0 - binaryTail v 0 := by
    unfold binaryTail
    rw [← (summable_binaryTail hu L).tsum_sub (summable_binaryTail hv L),
      ← (summable_binaryTail hu 0).tsum_sub (summable_binaryTail hv 0)]
    apply tsum_congr
    intro j
    rw [← sub_div, ← sub_div, zero_add, add_comm L]
    congr 1
    exact_mod_cast hp j
  have hbu := two_pow_mul_tsum_sub_binaryTail hu L
  have hbv := two_pow_mul_tsum_sub_binaryTail hv L
  rw [← binaryTail_zero] at hbu hbv
  refine ⟨hp, P 2 u - P 2 v, ?_⟩
  dsimp [P]
  push_cast
  linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.signedDifferencePeriod
