/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionSlots

/-! # Splicing unchanged prime blocks between consecutive selected slots -/

open Real
namespace RokickiConstant.SparseDeletion

theorem word_block {d f : ℕ → ℕ} {l r k : ℕ} (hl : l ≤ r)
    (h : ∀ i, l ≤ i → i < r → d i = f (i+k)) :
    word d r + 2^(r-l) * word f (l+k) =
      word f (r+k) + 2^(r-l) * word d l := by
  induction r, hl using Nat.le_induction with
  | base => simp [add_comm]
  | succ r hr ih =>
    have he := ih (fun i hi hu ↦ h i hi (by omega))
    rw [Nat.succ_sub hr, pow_succ', word_succ, Nat.succ_add, word_succ, h r hr (by omega)]
    linarith

/-- Retain one chosen bit, then append the input bits strictly before the next slot. -/
def appendBlock (l r k w : ℕ) (b : Bool) : ℕ :=
  inputWord (r+(k+1)) + 2^(r-(l+1)) * (2*w + b.toNat) -
    2^(r-(l+1)) * inputWord (l+1+(k+1))

noncomputable def outputWord (a : ℕ → Prop) := word (rokickiDigit ∘ selector a)

open Classical in
theorem output_word_step (a : ℕ → Prop) {l r k w : ℕ} (hl : pairSlot k = l)
    (hr : pairSlot (k+1) = r) (hr' : r+(k+1) ≤ 12288) (hw : outputWord a l = w) :
    outputWord a r = appendBlock l r k w (decide (a k)) := by
  subst l r w
  have hle : pairSlot k + 1 ≤ pairSlot (k+1) := pairSlot_rapid.1 (Nat.lt_succ_self k)
  have hd : (rokickiDigit ∘ selector a) (pairSlot k) = (decide (a k)).toNat := by
    rw [Function.comp_apply, selector_digit, switched_pair, baseline,
      (pair_choice (fun _ ↦ False) k).2 (by simp)]
    by_cases h : a k <;> simp [(pairSlot_pair k).2, h]
  have he : ∀ i, pairSlot k+1 ≤ i → i < pairSlot (k+1) →
      (rokickiDigit ∘ selector a) i = rokickiDigit (i+(k+1)) := by
    intro i hi hu
    have hn : i ∉ Set.range pairSlot := by
      rintro ⟨j, rfl⟩
      have := pairSlot_rapid.1.lt_iff_lt.mp hu
      have := pairSlot_rapid.1.monotone (by omega : j ≤ k)
      omega
    have hc : earlier i = k + 1 := by
      have h₁ : earlier (pairSlot k + 1) ≤ earlier i := Nat.count_monotone _ hi
      have h₂ : earlier i ≤ earlier (pairSlot (k+1)) := Nat.count_monotone _ hu.le
      have h₃ : earlier (pairSlot k + 1) = earlier (pairSlot k) + 1 := by
        simp [earlier, Nat.count_succ]
      rw [h₃, earlier_pair] at h₁
      rw [earlier_pair] at h₂
      exact le_antisymm h₂ h₁
    simp [outside_choice a hn, start, hc]
  have hb := word_block hle he
  rw [word_succ (rokickiDigit ∘ selector a) (pairSlot k), hd,
    inputWord_eq hr', inputWord_eq (show pairSlot k+1+(k+1) ≤ 12288 by omega)] at hb
  unfold outputWord appendBlock
  rw [← hb, Nat.add_sub_cancel]

end RokickiConstant.SparseDeletion
