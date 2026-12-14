/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTwistTargets
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Removing logarithms on an interval of prime heights -/

open Real Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
namespace RokickiConstant.MarkedMoments

private theorem decrease_weights {X Z : ℕ} (hx : 3 ≤ X) (hz : X ≤ Z)
    (f : ℕ → ℂ) {B : ℝ} (h : ∀ y ∈ Icc X Z, ‖∑ k ∈ Ico X y, log k • f k‖ ≤ B) :
    ‖∑ k ∈ Ico X Z, f k‖ ≤ B / log X := by
  let w (k : ℕ) := (log k)⁻¹
  let S (y : ℕ) := ∑ k ∈ Ico X y, f k
  let P (y : ℕ) := ∑ k ∈ Ico X y, log k • f k
  have hl {k : ℕ} (hk : X ≤ k) : 0 < log k :=
    log_pos (by exact_mod_cast (show 1 < k by omega))
  have he (y : ℕ) (hy : X ≤ y) (hyz : y ≤ Z) :
      ‖S y - w y • P y‖ ≤ (w X - w y) * B := by
    induction y, hy using Nat.le_induction with
    | base => simp [S,P]
    | succ y hy ih =>
      have hw : 0 ≤ w y - w (y+1) := sub_nonneg.mpr
        (inv_anti₀ (hl hy) (log_le_log (by exact_mod_cast (show 0 < y by omega))
          (by exact_mod_cast Nat.le_succ y)))
      have hs : S (y+1) = S y + f y := sum_Ico_succ_top hy _
      have hp : P (y+1) = P y + log y • f y := sum_Ico_succ_top hy _
      have hh : w y • P (y+1) = w y • P y + f y := by
        rw [hp, smul_add, smul_smul, show w y * log y = 1 from inv_mul_cancel₀ (hl hy).ne',
          one_smul]
      have ha : S (y+1) - w (y+1) • P (y+1) =
          S y - w y • P y + (w y - w (y+1)) • P (y+1) := by
        rw [hs, sub_smul, hh]
        abel
      rw [ha]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (h _ (mem_Icc.mpr ⟨by omega,hyz⟩)) hw)).trans_eq ?_
      ring
  have hw : 0 ≤ w Z := (inv_pos.mpr (hl hz)).le
  have ht := norm_add_le (S Z - w Z • P Z) (w Z • P Z)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw] at ht
  refine ht.trans ((add_le_add (he Z hz le_rfl)
    (mul_le_mul_of_nonneg_left (h Z (mem_Icc.mpr ⟨hz, le_rfl⟩)) hw)).trans_eq ?_)
  unfold w
  ring

private theorem interval_mangoldt {X Z y d : ℕ} (hx : 3 ≤ X) (hy : y ∈ Icc X Z)
    (χ : DirichletCharacter ℂ d) {E : ℝ} (h : ∀ z ∈ Icc 2 Z, ‖mangoldtTwist χ z‖ ≤ E) :
    ‖∑ k ∈ Ico X y, χ k * (vonMangoldt k : ℂ)‖ ≤ 2 * E := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
  have he (t : ℕ) (ht : X ≤ t) : Icc 1 (t-1) = Ico 1 t := by
    ext k
    rw [mem_Ico,mem_Icc]
    omega
  have hs := (norm_sub_le (mangoldtTwist χ (y-1)) (mangoldtTwist χ (X-1))).trans
    (add_le_add (h _ (mem_Icc.mpr ⟨by omega,by omega⟩)) (h _ (mem_Icc.mpr ⟨by omega,by omega⟩)))
  unfold mangoldtTwist at hs
  rw [he y h₁, he X le_rfl, ← sum_Ico_consecutive _ (by omega : 1 ≤ X) h₁,
    add_sub_cancel_left, ← two_mul] at hs
  exact hs

theorem primeTwistLaw_proof : primeTwistLaw := by
  intro X Z d χ E hx hz h
  let f (k : ℕ) := if k.Prime then χ k else 0
  rw [primeTwist, sum_filter]
  refine decrease_weights hx hz f ?_
  intro y hy
  let g (k : ℕ) := χ k * (vonMangoldt k : ℂ)
  have he : ∑ k ∈ Ico X y, log k • f k =
      (∑ k ∈ Ico X y, g k) - ∑ k ∈ Ico X y with ¬k.Prime, g k := by
    rw [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp [f,g,hk,vonMangoldt_apply_prime, Complex.real_smul, mul_comm]
    · simp [f,g,hk]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (interval_mangoldt hx hy χ h) ?_)
  refine (norm_sum_le _ _).trans ?_
  have hs : (Ico X y).filter (fun k ↦ ¬k.Prime) ⊆
      (Ioc 0 ⌊(Z : ℝ)⌋₊).filter (fun k ↦ ¬k.Prime) := by
    rw [Nat.floor_natCast]
    apply filter_subset_filter
    intro k hk
    have := mem_Ico.mp hk
    have := mem_Icc.mp hy
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hu := Chebyshev.psi_sub_theta_le (x := Z) (by exact_mod_cast (show 1 ≤ Z by omega))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hu
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := fun k ↦ vonMangoldt k)
    hs (fun _ _ _ ↦ vonMangoldt_nonneg)).trans hu)
  apply sum_le_sum
  intro k _
  rw [show g k = χ k * (vonMangoldt k : ℂ) from rfl, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

end RokickiConstant.MarkedMoments
