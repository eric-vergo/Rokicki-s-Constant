/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSyncTargets
import research.CrossBaseCoprimeGrid

/-! # Local tests on a five-digit binary window -/

namespace RokickiConstant.CrossBase.Sync

/-- The sparse phase bit after shifting by a power of four. -/
def bit (a i : ℕ) : ℕ := (a + i) % 2

/-- Complement both input bits for the negative sign. -/
def normBit (s : ℤ) (b : ℕ) : ℕ := if s = 1 then b else 1 - b

/-- Necessary intersection of the sparse first-digit interval with
the interval of three times the binary window. -/
def Allowed (e b d₀ d₁ d₂ d₃ d₄ : ℕ) : Prop :=
  let x : ℤ := 16 * d₀ + 8 * d₁ + 4 * d₂ + 2 * d₃ + (d₄ : ℤ)
  ∃ z : ℤ, 180 * x ≤ 32 * (60 * z + 15 * b + 5 - 4 * (1 + 3 * e)) ∧
    32 * (60 * z + 15 * b - 4 * (1 + 3 * e)) ≤ 180 * (x + 1)

set_option maxHeartbeats 1800000 in
/-- A toggle at an even index forces a toggle at the next index and
fixes the middle digit. A left boundary of a period-two run forces
a mismatch on the sparse side. -/
theorem rules {e b d₀ d₁ d₂ d₃ d₄ : ℕ} (he : e ≤ 1) (hb : b ≤ 1)
    (h₀ : d₀ ≤ 1) (h₁ : d₁ ≤ 1) (h₂ : d₂ ≤ 1) (h₃ : d₃ ≤ 1) (h₄ : d₄ ≤ 1)
    (h : Allowed e b d₀ d₁ d₂ d₃ d₄) :
    (d₀ ≠ d₂ → d₁ ≠ d₃ ∧ d₁ = b ∧ b ≠ e) ∧
    (d₁ ≠ d₃ → d₂ = d₄ → b ≠ e) ∧
    (d₀ = d₂ → d₁ = d₃ → d₂ = d₄ → b = e) := by
  obtain ⟨z, h, h'⟩ := h
  have hz : 0 ≤ z := by omega
  have hzu : z ≤ 3 := by omega
  interval_cases z <;> interval_cases e <;> interval_cases b <;>
    interval_cases d₃ <;> interval_cases d₂ <;> omega

variable {t a : ℕ} {A s : ℤ}

private theorem phase (ha : a ≤ 1) (i : ℕ) :
    ∃ z : ℤ, (4 : ℝ) ^ i * ((1 + 3 * a) / 15) =
      z + (1 + 3 * bit a i) / 15 := by
  induction i with
  | zero =>
    refine ⟨0, ?_⟩
    simp [bit, Nat.mod_eq_of_lt (by omega : a < 2)]
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨4 * z + bit a i, ?_⟩
    have h : (bit a i : ℝ) + bit a (i + 1) = 1 := by
      exact_mod_cast (show bit a i + bit a (i + 1) = 1 by unfold bit; omega)
    rw [pow_succ', mul_assoc, hz]
    push_cast
    linear_combination -h / 5

theorem phase_at (ha : a ≤ 1) (hc : (15 : ℤ) ∣ A + s * 2 ^ t * (1 + 3 * a))
    {i : ℕ} (ht : t ≤ 2 * i) :
    ∃ z : ℤ, (2 : ℝ) ^ (2 * i) * (A / (2 ^ t * 15)) =
      z - s * ((1 + 3 * bit a i) / 15) := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := phase ha i
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  have h : (A : ℝ) + s * 2 ^ t * (1 + 3 * a) = 15 * u := by exact_mod_cast hu
  refine ⟨2 ^ k * u - s * v, ?_⟩
  have hp : (4 : ℝ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  rw [hp, hk, pow_add] at hv
  rw [hk, pow_add]
  push_cast
  field_simp at hv ⊢
  linear_combination 2 ^ k * h - (s : ℝ) * hv

end RokickiConstant.CrossBase.Sync
