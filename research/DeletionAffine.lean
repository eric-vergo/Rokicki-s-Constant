/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionEvaluation

/-! # Affine approximations in the number field of the original reading -/

open Filter Topology NumberField
namespace RokickiConstant.SparseDeletion

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℝ} {e : ℕ → ℕ}

theorem controlled.constant (σ : K →+* ℝ) (e : ℕ → ℕ) (z : K) :
    controlled σ e (fun _ ↦ σ z) := by
  have halg : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨m, hm, hi⟩ := halg.exists_integral_multiple
  let b := m.natAbs ^ 2
  have hb : 0 < b := pow_pos (Int.natAbs_pos.mpr hm) _
  have hz : IsIntegral ℤ ((b : K) * z) := by
    have he : (b : K) = (m : K) * m := by
      have h : (b : ℤ) = m * m := by simp [b, Nat.cast_natAbs, sq]
      exact_mod_cast h
    rw [zsmul_eq_mul] at hi
    rw [he, mul_assoc]
    exact (isIntegral_intCast _).mul hi
  refine ⟨b, 0, hb, house (b * z), house_nonneg _, fun n ↦
    ⟨b * z, hz, by simp, ?_⟩⟩
  simp only [zero_mul, pow_zero, mul_one]
  exact le_mul_of_one_le_right (house_nonneg _)
    (one_le_pow₀ (by exact_mod_cast hb : 1 ≤ (b : ℝ)))

theorem controlled.affine {x : ℕ → ℝ} (σ : K →+* ℝ) (z : K)
    (he : ∀ n, n + 1 ≤ e n) (hz : σ z ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ n, ∃ m : ℤ, (2 : ℝ) ^ e n * (x n - 2 ^ (n + 1) * σ z) = m) :
    controlled σ e x := by
  have hp (n : ℕ) : (2 : ℝ) ^ (n + 1) ≤ 2 ^ e n :=
    pow_le_pow_right₀ (by norm_num) (he n)
  have hc := controlled.dyadic σ hg (fun n ↦ by
    apply abs_le.mpr
    have hu := mul_le_of_le_one_right (by positivity : 0 ≤ (2 : ℝ) ^ (n+1)) hz.2
    have hl := mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (n+1)) hz.1
    have ha : 1 ≤ (2 : ℝ) ^ e n := one_le_pow₀ (by norm_num)
    constructor <;> linarith [(hx n).1, (hx n).2, hp n])
  have ht : controlled σ e (fun n ↦ (2 : ℝ) ^ (n + 1)) := by
    refine controlled.dyadic σ (fun n ↦ ⟨2 ^ e n * 2 ^ (n + 1), by push_cast; rfl⟩)
      (fun n ↦ ?_)
    rw [abs_of_pos (by positivity)]
    exact hp n
  simpa using hc.add (ht.mul (controlled.constant σ e z))

end RokickiConstant.SparseDeletion
