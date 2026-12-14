/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCoordinate

/-! # Recovery from all coordinates on the class of eventual prime congruences -/

open Filter Finset
namespace RokickiConstant.GapModel

theorem bitPrefix_inj {d e : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (he : ∀ k, e k ≤ 1)
    {N : ℕ} (h : bitPrefix d N = bitPrefix e N) : ∀ k < N, d k = e k := by
  induction N with
  | zero => simp
  | succ N ih =>
    unfold bitPrefix at h
    rw [sum_range_succ_mul_two_pow, sum_range_succ_mul_two_pow] at h
    have hdN := hd N
    have heN := he N
    intro k hk
    rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with h'|h'
    · subst k
      omega
    · exact ih (by unfold bitPrefix; omega) k h'

theorem coordinate_bit_eq {x y : ℕ → ℕ} (hx : agrees x) (hy : agrees y) {j : ℕ}
    (hc : coordinate x j = coordinate y j) (k : ℕ) : bit x j k = bit y j k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((agrees_bit hx j).and (agrees_bit hy j))
  let m := N + k + 1
  have he := coordinate_diff (x := x) (y := y) (j := j) (N := m)
    (fun i hi ↦ (hN i (by unfold m at hi; omega)).1.trans
      (hN i (by unfold m at hi; omega)).2.symm)
  rw [hc, sub_self] at he
  have hh : bitPrefix (bit x j) m = bitPrefix (bit y j) m := by
    exact_mod_cast sub_eq_zero.mp he.symm
  exact bitPrefix_inj (bit_le_one x j) (bit_le_one y j) hh k (by unfold m; omega)

theorem coordinateRecoveryLaw_proof : coordinateRecoveryLaw := by
  intro x y hx hy h₀ hc
  funext k
  cases k with
  | zero => exact h₀
  | succ k =>
    let m := x (k+1) + y (k+1)
    have h₁ : x (k+1) < 2^m := lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
    have h₂ : y (k+1) < 2^m := lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
    have ht : x (k+1) % 2^m = y (k+1) % 2^m := by
      rw [Nat.mod_two_pow_eq_sum, Nat.mod_two_pow_eq_sum]
      exact sum_congr rfl fun j _ ↦ congrArg (· * 2^j)
        (coordinate_bit_eq hx hy (congrFun hc j) k)
    rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at ht

end RokickiConstant.GapModel
