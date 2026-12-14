/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeGram
import Mathlib.Tactic.Linarith

/-! # Completing a signed triangular sum via multiplicative character shifts -/

open Finset
open scoped ComplexConjugate

namespace RokickiConstant.MarkedMoments

variable {ℓ : ℕ} [Fact ℓ.Prime] {χ : DirichletCharacter ℂ ℓ}

private theorem residues_injective {H : ℕ} (hH : H ≤ ℓ) :
    Set.InjOn (fun i : ℕ ↦ (i : ZMod ℓ)) (range H) := by
  intro i hi j hj he
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hH),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hH)] using congrArg ZMod.val he

theorem character_energy (hχ : χ ≠ 1) {H : ℕ} (hH : H ≤ ℓ) (v : ℕ → ℂ) :
    ∑ x : ZMod ℓ, ‖∑ j ∈ range H, χ (x-j) * v j‖^2 =
      ℓ * (∑ j ∈ range H, ‖v j‖^2) - ‖∑ j ∈ range H, v j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range H,
        ((if j = i then (ℓ : ℂ) else 0) - 1) * (v j * conj (v i)) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have he : ((j : ZMod ℓ) = i) ↔ j = i :=
        ⟨fun h ↦ residues_injective hH hj hi h, by intro h; rw [h]⟩
      have hg := primeCharacterGram hχ j i
      simp only [he] at hg
      rw [← hg, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      simp [sub_mul, ite_mul, sum_sub_distrib, sum_ite_eq']
      apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]

theorem characterWindow_le (hχ : χ ≠ 1) {H : ℕ} (hH : H ≤ ℓ)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖characterWindow χ H z‖ ≤ H * Real.sqrt ℓ := by
  let f (x : ZMod ℓ) := ∑ j ∈ range H, χ (x-j) * z^j
  have hs : ∑ i ∈ range H, ‖f i‖^2 ≤ (ℓ : ℝ) * H := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun x ↦ ‖f x‖^2)
      (subset_univ ((range H).image (fun i : ℕ ↦ (i : ZMod ℓ)))) (fun _ _ _ ↦ sq_nonneg _)
    rw [sum_image (residues_injective hH)] at h
    refine h.trans ?_
    unfold f
    rw [character_energy hχ hH (fun j ↦ z^j)]
    simp [norm_pow, hz]
  have he : characterWindow χ H z = ∑ i ∈ range H, conj (z^i) * f i := by
    unfold characterWindow f
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, norm_pow, hz, one_pow, one_mul]
  apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp
  have hc := sum_mul_sq_le_sq_mul_sq (range H) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg H)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem primeCompletionLaw_proof : primeCompletionLaw := by
  intro ℓ _ χ hχ
  refine ⟨primeCharacterGram hχ, ?_⟩
  intro H hH
  have h := characterWindow_le hχ hH
  refine ⟨h,?_⟩
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num), mul_two]
  exact (norm_add_le _ _).trans (add_le_add (h _ Complex.norm_I) (h _ (by simp)))

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeCompletionLaw_proof
