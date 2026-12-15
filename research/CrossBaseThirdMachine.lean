/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseThirdTargets

/-! # A three-state rule with no periodic solution -/

namespace RokickiConstant.CrossBase.Third

/-- The state is the even-position integer part of a tripled binary tail,
reflected on one parity. The bit records a wrap relative to the alternating phase. -/
structure Machine (D z : ℕ → ℤ) : Prop where
  state : ∀ i, 0 ≤ D i ∧ D i ≤ 2
  bit : ∀ i, 0 ≤ z i ∧ z i ≤ 1
  step : ∀ i, D (i + 1) = (1 - D i + z i) % 3
  even : ∀ i, z (2 * i) = if D i = 2 then 1 else 0
  odd : ∀ i, z (2 * i + 1) = if D i = z i then 1 else 0

variable {D z : ℕ → ℤ}

private theorem pair (h : Machine D z) (i : ℕ) :
    (z (2 * i) = 1 ↔ D i = 2) ∧ (z (2 * i + 1) = 1 ↔ D (i + 1) = 1) := by
  rw [h.even, h.odd, h.step]
  have := h.state i
  have := h.bit i
  split_ifs <;> omega

private theorem state_shift (h : Machine D z) {P : ℕ} (hp : Function.Periodic z (2 * P))
    (i : ℕ) : D (i + 1 + P) = D (i + 1) := by
  have h₁ := (pair h i).2
  have h₂ := (pair h (i + 1)).1
  have h₃ := (pair h (i + P)).2
  have h₄ := (pair h (i + 1 + P)).1
  rw [show 2 * (i + P) + 1 = 2 * i + 1 + 2 * P by omega, hp,
    show i + P + 1 = i + 1 + P by omega] at h₃
  rw [Nat.mul_add, hp] at h₄
  have := h.state (i + 1)
  have := h.state (i + 1 + P)
  omega

private theorem halve (h : Machine D z) {P : ℕ} (hP : 0 < P)
    (hp : Function.Periodic z (2 * P)) : Function.Periodic z P := by
  have hpos (i : ℕ) : z (i + 1 + P) = z (i + 1) := by
    have h₁ := h.step (i + 1)
    have h₂ := h.step (i + 1 + P)
    rw [show i + 1 + P + 1 = i + 1 + 1 + P by omega, state_shift h hp,
      state_shift h hp] at h₂
    have := h.bit (i + 1)
    have := h.bit (i + 1 + P)
    omega
  intro i
  have ht := hpos (i + 2 * P - 1)
  rw [show i + 2 * P - 1 + 1 = i + 2 * P by omega, Nat.add_right_comm, hp, hp] at ht
  exact ht

private theorem first_four (h : Machine D z) :
    z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by
  have seed : D 2 = 1 ∧ z 2 = 0 ∧ z 3 = 1 := by
    obtain ⟨hd₀, hd₁⟩ := h.state 0
    have h₀ := h.even 0
    have h₁ := h.odd 0
    have h₂ := h.even 1
    have h₃ := h.odd 1
    have s₀ := h.step 0
    have s₁ := h.step 1
    norm_num at h₀ h₁ h₂ h₃ s₀ s₁
    interval_cases he : D 0 <;> norm_num [he] at h₀ <;>
      norm_num [he, h₀] at s₀ h₁ <;> norm_num [s₀, h₁] at s₁ h₂ h₃ <;> omega
  obtain ⟨hD, h₂, h₃⟩ := seed
  have hs := h.step 2
  norm_num [hD, h₂] at hs
  have h₄ := h.even 2
  have h₅ := h.odd 2
  have h₆ := h.even 3
  have h₇ := h.odd 3
  norm_num [hD, h₂, h₃, hs] at h₄ h₅ h₆ h₇
  exact ⟨h₄, h₅, h₆, h₇⟩

private theorem no_odd_four (h : Machine D z) (i : ℕ)
    (h₁ : z (2 * i + 1) = 0) (h₂ : z (2 * i + 2) = 0)
    (h₃ : z (2 * i + 3) = 0) (h₄ : z (2 * i + 4) = 0) : False := by
  have hstep (n : ℕ) (h₁ : z (2 * n + 1) = 0) (h₂ : z (2 * n + 2) = 0) : D (n + 1) = 0 := by
    have := h.state (n + 1)
    have ho := (pair h n).2
    have he := (pair h (n + 1)).1
    rw [Nat.mul_succ] at he
    omega
  have hs := h.step (i + 1)
  rw [show 2 * i + 3 = 2 * (i + 1) + 1 by omega] at h₃
  rw [show 2 * i + 4 = 2 * (i + 1) + 2 by omega] at h₄
  rw [hstep i h₁ h₂, hstep (i + 1) h₃ h₄] at hs
  have := h.bit (i + 1)
  omega

/-- Every even period would halve. The forced 0000 at index four cannot move
to an odd index, so there is no positive period. -/
theorem Machine.not_periodic (h : Machine D z) (P : ℕ) (hP : 0 < P)
    (hp : Function.Periodic z P) : False := by
  induction P using Nat.strong_induction_on
  rename_i P ih
  rcases Nat.even_or_odd P with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show P = 2 * k by omega] at hp
    exact ih k (by omega) (by omega) (halve h (by omega) hp)
  · obtain ⟨h₄, h₅, h₆, h₇⟩ := first_four h
    apply no_odd_four h (k + 2)
    · rwa [show 2 * (k + 2) + 1 = 4 + P by omega, hp]
    · rwa [show 2 * (k + 2) + 2 = 5 + P by omega, hp]
    · rwa [show 2 * (k + 2) + 3 = 6 + P by omega, hp]
    · rwa [show 2 * (k + 2) + 4 = 7 + P by omega, hp]

end RokickiConstant.CrossBase.Third

#print axioms RokickiConstant.CrossBase.Third.Machine.not_periodic
