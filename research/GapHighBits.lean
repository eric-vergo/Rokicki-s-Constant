/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapNondyadic

/-! # Equality of all high coordinates forces equality of every sufficiently late entry -/

open Filter Finset
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

theorem eventuallyEq_of_high {x : ℕ → ℕ} (hx : agrees x)
    (hc : ∀ᶠ j in atTop, coordinate x j = Real.primeBitCoordinate j) :
    x =ᶠ[atTop] primes := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hc
  filter_upwards [hx K, eventually_gt_atTop 0] with n hmod hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he (j : ℕ) : bit x j k = bit primes j k := by
    rcases lt_or_ge j K with hj|hj
    · exact bit_eq (hmod.of_dvd (pow_dvd_pow 2 hj))
    · exact coordinate_bit_eq hx (fun _ ↦ Eventually.of_forall fun _ ↦ Nat.ModEq.refl _)
        (hK j hj) k
  let m := x (k+1) + primes (k+1)
  have h₁ : x (k+1) < 2^m := lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  have h₂ : primes (k+1) < 2^m := lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
  have ht : x (k+1) % 2^m = primes (k+1) % 2^m := by
    rw [Nat.mod_two_pow_eq_sum, Nat.mod_two_pow_eq_sum]
    exact sum_congr rfl fun j _ ↦ congrArg (· * 2^j) (he j)
  rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at ht

theorem frequent_changes {x : ℕ → ℕ} {q : ℝ} (hx : agrees x)
    (hs : HasSum (term x) q) (hq : ¬dyadic (q-primeSeries)) :
    (∃ᶠ n in atTop, x n ≠ primes n) ∧
    (∃ᶠ j in atTop, coordinate x j ≠ Real.primeBitCoordinate j) := by
  have hne : ¬ x =ᶠ[atTop] primes :=
    fun h ↦ hq (dyadic_of_eventuallyEq hs hasSum_primeSeries h)
  simp only [Filter.Frequently, not_not]
  exact ⟨hne, fun h ↦ hne (eventuallyEq_of_high hx h)⟩

end RokickiConstant.GapModel
