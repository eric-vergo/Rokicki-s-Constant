/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.NumberField.House

/-! # Controlling polynomial evaluations in a fixed number field -/

open Filter Topology NumberField
namespace RokickiConstant.SparseDeletion

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℝ} {e : ℕ → ℕ}
  {x y : ℕ → ℝ}

/-- Clearing a fixed multiple of a dyadic denominator gives an algebraic
integer whose conjugates are bounded by a constant times the denominator squared. -/
def controlled (σ : K →+* ℝ) (e : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ b d : ℕ, 0 < b ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    let s := b * 2 ^ (d * e n)
    ∃ z : K, IsIntegral ℤ z ∧ σ z = s * x n ∧ house z ≤ C * (s : ℝ) ^ 2

theorem controlled.add (hx : controlled σ e x) (hy : controlled σ e y) :
    controlled σ e (fun n ↦ x n + y n) := by
  obtain ⟨b, d, hb, C, hC, hx⟩ := hx
  obtain ⟨c, f, hc, D, hD, hy⟩ := hy
  refine ⟨b*c, d+f, by positivity, C+D, by positivity, fun n ↦ ?_⟩
  let s := b * 2 ^ (d * e n)
  let t := c * 2 ^ (f * e n)
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast show 0 < s by unfold s; positivity
  have ht : 1 ≤ (t : ℝ) := by exact_mod_cast show 0 < t by unfold t; positivity
  have he : b * c * 2 ^ ((d + f) * e n) = s*t := by
    unfold s t
    rw [add_mul, pow_add]
    ring
  obtain ⟨u, hu, hsu, hbu⟩ := hx n
  obtain ⟨v, hv, htv, hbv⟩ := hy n
  rw [he]
  refine ⟨t * u + s * v, ((isIntegral_natCast t).mul hu).add ((isIntegral_natCast s).mul hv),
    ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_natCast, map_natCast, hsu, htv, Nat.cast_mul s t]
    unfold s t
    ring
  refine (house_add_le _ _).trans ?_
  rw [house_nat_mul, house_nat_mul, Nat.cast_mul s t, add_mul, mul_pow]
  apply add_le_add
  · calc
      _ ≤ (t : ℝ)^2 * (C * (s : ℝ)^2) :=
        mul_le_mul (le_self_pow₀ ht (by decide)) hbu (house_nonneg _) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (s : ℝ)^2 * (D * (t : ℝ)^2) :=
        mul_le_mul (le_self_pow₀ hs (by decide)) hbv (house_nonneg _) (by positivity)
      _ = _ := by ring

theorem controlled.mul (hx : controlled σ e x) (hy : controlled σ e y) :
    controlled σ e (fun n ↦ x n * y n) := by
  obtain ⟨b, d, hb, C, hC, hx⟩ := hx
  obtain ⟨c, f, hc, D, hD, hy⟩ := hy
  refine ⟨b*c, d+f, by positivity, C*D, by positivity, fun n ↦ ?_⟩
  obtain ⟨u, hu, hsu, hbu⟩ := hx n
  obtain ⟨v, hv, htv, hbv⟩ := hy n
  refine ⟨u*v, hu.mul hv, ?_, ?_⟩
  · rw [map_mul, hsu, htv, add_mul, pow_add]
    push_cast
    ring
  refine (house_mul_le _ _).trans ((mul_le_mul hbu hbv (house_nonneg _) (by positivity)).trans_eq ?_)
  rw [add_mul, pow_add]
  push_cast
  ring

end RokickiConstant.SparseDeletion
