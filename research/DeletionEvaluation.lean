/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionGrid
import research.DeletionNorm

/-! # Polynomial vanishing on fast approximations in a number field -/

open Filter Topology NumberField MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℝ} {e : ℕ → ℕ}

theorem controlled.rat (σ : K →+* ℝ) (e : ℕ → ℕ) (a : ℚ) :
    controlled σ e (fun _ ↦ (a : ℝ)) := by
  refine ⟨a.den, 0, a.den_pos, |(a.num : ℝ)|, by positivity, fun n ↦
    ⟨a.num, isIntegral_intCast _, ?_, ?_⟩⟩
  · simp only [zero_mul, pow_zero, mul_one, map_intCast, Rat.cast_def]
    have hp : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    field_simp
  · simp only [house_intCast, Int.cast_abs, zero_mul, pow_zero, mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast a.den_pos : 1 ≤ (a.den : ℝ)))

theorem controlled.dyadic {x : ℕ → ℝ} (σ : K →+* ℝ)
    (hg : ∀ n, ∃ z : ℤ, (2 : ℝ) ^ e n * x n = z)
    (hb : ∀ n, |x n| ≤ 2 ^ e n) : controlled σ e x := by
  refine ⟨1, 1, by decide, 1, le_rfl.trans zero_le_one, fun n ↦ ?_⟩
  obtain ⟨z, hz⟩ := hg n
  refine ⟨z, isIntegral_intCast _, by simpa using hz.symm, ?_⟩
  simp only [house_intCast, Int.cast_abs, ← hz, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (2 : ℝ) ^ e n), one_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
  exact mul_le_mul_of_nonneg_left (hb n) (by positivity)

theorem controlled.aeval {ι : Type} {y : ℕ → ι → ℝ}
    (hy : ∀ i, controlled σ e (fun n ↦ y n i)) (P : MvPolynomial ι ℚ) :
    controlled σ e (fun n ↦ MvPolynomial.aeval (y n) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact controlled.rat σ e a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hy i)

theorem controlled_transfer {ι : Type} {x : ι → ℝ} {y : ℕ → ι → ℝ}
    (hy : ∀ i, controlled σ e (fun n ↦ y n i))
    (ht : ∀ i (D : ℕ), Tendsto (fun n ↦ (2 : ℝ) ^ (D * e n) * (y n i - x i))
      atTop (𝓝 0)) (P : MvPolynomial ι ℚ) (hp : aeval x P = 0) :
    ∀ᶠ n in atTop, aeval (y n) P = 0 := by
  apply (controlled.aeval hy P).vanish
  intro D
  simpa only [hp, sub_zero] using fast_eval ht D P

end RokickiConstant.SparseDeletion
