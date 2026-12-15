/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseColumnSplit
import research.CrossBaseDescent

/-! # Period transfer for a paired signed difference -/

namespace RokickiConstant.CrossBase.Column

variable {w u : ℕ → ℕ} {L P : ℕ}

private theorem small_difference (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hc : ∀ i, (w i ≤ u i ∧ w (i + L) ≤ u (i + L)) ∨
      (u i ≤ w i ∧ u (i + L) ≤ w (i + L))) (i : ℕ) :
    (expansionTail 4 w (i + L) - expansionTail 4 u (i + L)) -
      (expansionTail 4 w i - expansionTail 4 u i) ∈ Set.Ioo (-(1 / 2)) (1 / 2) := by
  have bd {v : ℕ → ℕ} (hv : ∀ j, v j ≤ 1) (k : ℕ) :
      0 ≤ 4 * expansionTail 4 v k - v k ∧ 4 * expansionTail 4 v k - v k ≤ 1 / 3 := by
    have h := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hv (k + 1)
    rw [expansionTail_succ (by decide) (fun j ↦ (hv j).trans_lt (by decide : 1 < 4))] at h
    norm_num at h
    constructor <;> linarith [h.1, h.2]
  have hd : (w (i + L) : ℝ) - u (i + L) - (w i - (u i : ℝ)) ∈ Set.Icc (-1) 1 := by
    have := hw i
    have := hu i
    have := hw (i + L)
    have := hu (i + L)
    have := hc i
    constructor
    · exact_mod_cast (show (-1 : ℤ) ≤ (w (i + L) : ℤ) - u (i + L) - (w i - (u i : ℤ)) by omega)
    · exact_mod_cast (show (w (i + L) : ℤ) - u (i + L) - (w i - (u i : ℤ)) ≤ 1 by omega)
  constructor <;> linarith [(bd hw i).1, (bd hw i).2, (bd hu i).1, (bd hu i).2,
    (bd hw (i + L)).1, (bd hw (i + L)).2, (bd hu (i + L)).1, (bd hu (i + L)).2,
    hd.1, hd.2]

set_option maxHeartbeats 500000 in
/-- Pairing shifts halves the negating exponent and preserves the odd
period, provided both signs are compatible at that period. -/
theorem sparse_period (hw : ∀ i, w i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (hc : ∀ i, (w i ≤ u i ∧ w (i + L) ≤ u (i + L)) ∨
      (u i ≤ w i ∧ u (i + L) ≤ w (i + L)))
    (hg : ∃ z : ℤ, (4 ^ P + 1) * (4 ^ L - 1) *
      (expansionTail 4 w 0 - expansionTail 4 u 0) = z) :
    Function.Periodic (fun i ↦ (w i : ℤ) - u i + (w (i + P) - (u (i + P) : ℤ))) L := by
  let y i := expansionTail 4 w i - expansionTail 4 u i
  let t i := y i + y (i + P)
  let d (i : ℕ) : ℤ := (w i : ℤ) - u i + (w (i + P) - (u (i + P) : ℤ))
  have hs (i : ℕ) : t (i + 1) = 4 * t i - d i := by
    dsimp [t, y, d]
    rw [add_right_comm i 1 P]
    simp only [expansionTail_succ (by decide) (fun j ↦ (hw j).trans_lt (by decide : 1 < 4)),
      expansionTail_succ (by decide) (fun j ↦ (hu j).trans_lt (by decide : 1 < 4))]
    push_cast
    ring
  have sh (k : ℕ) : ∃ z : ℤ, (4 : ℝ) ^ k * y 0 - y k = z := by
    have h {v : ℕ → ℕ} (hv : ∀ i, v i ≤ 1) := pow_mul_tsum_sub_expansionTail
      (by decide : 2 ≤ 4) (fun i ↦ (hv i).trans_lt (by decide : 1 < 4)) k
    have h₁ := h hw
    have h₂ := h hu
    rw [← expansionTail_zero] at h₁ h₂
    refine ⟨(∑ i ∈ Finset.range k, (w i : ℤ) * 4 ^ (k - 1 - i)) -
      ∑ i ∈ Finset.range k, (u i : ℤ) * 4 ^ (k - 1 - i), ?_⟩
    dsimp [y]
    push_cast at h₁ h₂ ⊢
    linarith
  have hi (i : ℕ) : ∃ a : ℤ, t (i + L) - t i = a := by
    induction i with
    | zero =>
      obtain ⟨a, ha⟩ := sh P
      obtain ⟨b, hb⟩ := sh L
      obtain ⟨c, hc⟩ := sh (L + P)
      obtain ⟨z, hz⟩ := hg
      rw [pow_add] at hc
      change (4 ^ P + 1) * (4 ^ L - 1) * y 0 = z at hz
      refine ⟨z + a - b - c, ?_⟩
      simp only [t, zero_add, Int.cast_sub, Int.cast_add]
      linear_combination hz + ha - hb - hc
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨4 * a - d (i + L) + d i, ?_⟩
      rw [add_right_comm i 1 L, hs, hs]
      push_cast
      linarith
  have he (i : ℕ) : t (i + L) = t i := by
    obtain ⟨a, ha⟩ := hi i
    have h₁ := small_difference hw hu hc i
    have h₂ := small_difference hw hu hc (i + P)
    dsimp [t, y] at ha
    rw [add_right_comm i L P] at ha
    have h₃ : -1 < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith [h₁.1, h₂.1])
    have h₄ : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith [h₁.2, h₂.2])
    rw [show a = 0 by omega, Int.cast_zero, ← add_right_comm i L P] at ha
    exact sub_eq_zero.mp ha
  intro i
  have h := he (i + 1)
  rw [add_right_comm i 1 L, hs, hs, he] at h
  change d (i + L) = d i
  exact_mod_cast (show (d (i + L) : ℝ) = d i by linarith)

end RokickiConstant.CrossBase.Column

#print axioms RokickiConstant.CrossBase.Column.sparse_period
