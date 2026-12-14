/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareSample

/-! # Restoring a missing digit changes a sparse sample -/

open Finset
namespace RokickiConstant.EvenSquares

/-- Restoring a deleted prime leaves the representative of the shared sign unchanged. -/
theorem keep_restore {ω τ : Stream} {i : ℕ} (hi : ¬ keep ω i)
    (hτ : τ (i + 1) ≠ 0) (he : ∀ j, j ≠ i + 1 → τ j = ω j) (j : ℕ) :
    keep τ j ↔ keep ω j ∨ j = i := by
  by_cases hj : j = i
  · exact iff_of_true (Or.inl (hj.symm ▸ hτ)) (Or.inr hj)
  unfold keep at *
  rw [he 0 (by omega), he (j + 1) (by omega)]
  have hh : ∀ r, r ≠ i → τ (r + 1) = ω (r + 1) := fun r hr ↦ he _ (by omega)
  constructor
  · rintro (h | ⟨h₀, h₃, h⟩)
    · exact Or.inl (Or.inl h)
    refine Or.inl (Or.inr ⟨h₀, h₃, fun r hr hz hq ↦ ?_⟩)
    by_cases hr' : r = i
    · subst r
      exact hi (Or.inr ⟨h₀, hq, fun t ht ↦ by rw [← hh t ht.ne]; exact h t (ht.trans hr)⟩)
    exact h r hr ((hh r hr').trans hz) hq
  · rintro ((h | ⟨h₀, h₃, h⟩) | h)
    · exact Or.inl h
    · refine Or.inr ⟨h₀, h₃, fun r hr hz ↦ ?_⟩
      by_cases hr' : r = i
      · subst r; exact (hτ hz).elim
      exact h r hr ((hh r hr').symm.trans hz)
    · exact (hj h).elim

open Classical in
private theorem count_insert {P Q : ℕ → Prop} {i : ℕ} (hi : ¬ P i)
    (he : ∀ j, Q j ↔ P j ∨ j = i) (n : ℕ) :
    Nat.count Q n = Nat.count P n + if i < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih, he n]
    split_ifs <;> grind

/-- If a digit is restored before an interior tail, the represented number changes. -/
theorem restore_ne {ω τ : Stream} {K i : ℕ} (h : ω ∈ boundedCharge K)
    (hi : ¬ keep ω i) (he : ∀ j, keep τ j ↔ keep ω j ∨ j = i) :
    readStream τ ≠ readStream ω := by
  classical
  let t := Nat.count (keep ω) i
  let s := Nat.nth (keep ω)
  let r := Nat.nth (keep τ)
  have hinf := bounded_infinite h
  have hr (j : ℕ) : r (j + if t ≤ j then 1 else 0) = s j := by
    have hj : keep ω (s j) := Nat.nth_mem_of_infinite hinf j
    have hc : Nat.count (keep ω) (s j) = j := Nat.count_nth_of_infinite hinf j
    have hlt : i < s j ↔ t ≤ j := by
      refine ⟨fun hlt ↦ (Nat.count_monotone (keep ω) hlt.le).trans_eq hc, fun ht ↦ ?_⟩
      exact lt_of_not_ge fun hle ↦ (eq_or_lt_of_le hle).elim
        (fun he ↦ hi (he ▸ hj))
        (fun hl ↦ (Nat.count_strict_mono hj hl).not_ge (ht.trans_eq hc.symm))
    have hc' := count_insert hi he (s j)
    simp only [hc, hlt] at hc'
    exact hc' ▸ Nat.nth_count ((he _).mpr (Or.inl hj))
  intro hx
  let d (u : ℕ → ℕ) := Real.rokickiDigit ∘ u
  have hd (u : ℕ → ℕ) (j) : d u j ≤ 1 := Real.rokickiDigit_le_one _
  have hp (j : ℕ) (hj : j ≤ t) : binaryTail (d r) j = binaryTail (d s) j := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      have he' : r j = s j := by simpa [show ¬ t ≤ j by omega] using hr j
      rw [binaryTail_succ (hd r), binaryTail_succ (hd s), ih (by omega)]
      simp [d, he']
  have hs : binaryTail (d r) (t + 1) = binaryTail (d s) t := by
    apply tsum_congr
    intro j
    have he' := hr (t + j)
    rw [if_pos (by omega : t ≤ t + j), Nat.add_right_comm] at he'
    simp [d, he']
  rw [binaryTail_succ (hd r), hp t le_rfl] at hs
  have hl : binaryTail (d s) t ∈ Set.Ioo (0 : ℝ) 1 := sparse_tail (bounded_sparse h) t
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd r t) with h₀ | h₁
  · rw [h₀, Nat.cast_zero] at hs; linarith [hl.1]
  · rw [h₁, Nat.cast_one] at hs; linarith [hl.2]

end RokickiConstant.EvenSquares
