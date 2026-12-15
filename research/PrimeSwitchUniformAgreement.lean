/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformTargets

/-! # An integer approximation from agreement of fractional bits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem cut_eq (z : ℝ) (i : ℕ) :
    ⌊(2:ℝ)^(i+1)*z⌋ = 2 * ⌊(2:ℝ)^i*z⌋ + fractionalBit z i := by
  have h : ⌊(2:ℝ)^(i+1)*z⌋ / ((2:ℕ):ℤ) = ⌊(2:ℝ)^i*z⌋ := by
    rw [← Int.floor_div_natCast (n := 2),Nat.cast_ofNat,pow_succ]
    congr 1
    ring
  unfold fractionalBit
  omega

theorem integer_of_agreement {y : ℝ} {i L h : ℕ}
    (he : ∀ j ∈ Ico i (i+L), fractionalBit y j = fractionalBit y (j+h)) :
    ∃ v : ℤ, |(2:ℝ)^L*((2:ℝ)^i*(2^h-1)*y-v)| < 1 := by
  let F (j : ℕ) := ⌊(2:ℝ)^j*y⌋
  have hu : F (i+L+h) - F (i+L) = 2^L * (F (i+h) - F i) := by
    induction L with
    | zero => simp
    | succ L ih =>
      have hx := he (i+L) (mem_Ico.mpr (by omega))
      have ht := ih fun j hj ↦ he j (mem_Ico.mpr (by have := mem_Ico.mp hj; omega))
      rw [pow_succ',mul_assoc,← ht,← add_assoc]
      unfold F
      rw [show i+L+1+h = i+L+h+1 by omega,cut_eq,cut_eq,hx]
      ring
  refine ⟨F (i+h) - F i,?_⟩
  have hz (k : ℕ) : 0 ≤ (2:ℝ)^k*y-F k ∧ (2:ℝ)^k*y-F k < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _),by unfold F; linarith [Int.lt_floor_add_one ((2:ℝ)^k*y)]⟩
  have ht := congrArg (Int.cast (R := ℝ)) hu
  push_cast at ht ⊢
  have h₁ := hz (i+L+h)
  have h₂ := hz (i+L)
  simp only [pow_add] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,ht]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.integer_of_agreement
