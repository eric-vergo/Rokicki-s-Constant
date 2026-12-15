/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagLinearTargets

/-! # A sparse pulse meets any finite list of even-moment bounds -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

theorem scalarBarrier_proof : scalarBarrier := by
  intro c hc R d₀
  obtain ⟨L,hL⟩ := exists_nat_gt (max ((d₀:ℝ)+1) (2/c))
  have hb := (max_lt_iff.mp hL).1
  have hl := (div_lt_iff₀ hc).mp (max_lt_iff.mp hL).2
  have hl₀ : d₀+1 ≤ L := by exact_mod_cast hb.le
  have hl₁ : 1 ≤ L := by omega
  let d := L^(2*R+1)
  have hd : L ≤ d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < L)
      (by omega : 1 ≤ 2*R+1))
  have hd₁ := hl₁.trans hd
  let s := range (d*L)
  let D (x : ℕ) : ℝ := if x = 0 then 2*(d:ℝ)^2 else 0
  let T (x : ℕ) : ℝ := if x = 0 then d*(L:ℝ) else 0
  have hz : 0 ∈ s := mem_range.mpr (by positivity)
  have hcard : (s.card:ℝ) = (d:ℝ)*L := by simp [s]
  refine ⟨d,by omega,hd₁,s,⟨0,hz⟩,D,D,T,?_,?_,?_,?_⟩
  · intro x _
    unfold D
    split <;> rw [abs_of_nonneg (by positivity)] <;> constructor
    · positivity
    · exact ⟨le_rfl,le_rfl,le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
    · exact le_rfl
    · exact ⟨by positivity,by positivity,by positivity⟩
  · rw [sum_eq_single_of_mem 0 hz (by intro i _ hi; simp [D,T,hi]),hcard]
    simp only [D,T,if_true]
    have hs : (L:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d:ℝ)^2*L)]
  · intro r hr hR
    rw [sum_eq_single_of_mem 0 hz (by
      intro i _ hi
      simp [T,hi,zero_pow (by omega : 2*r ≠ 0)]),hcard]
    simp only [T,if_true,mul_pow]
    have hs : (L:ℝ)^(2*r) ≤ (d:ℝ)*L := by
      rw [show (d:ℝ) = (L:ℝ)^(2*R+1) by exact_mod_cast (rfl : d = L^(2*R+1)),← pow_succ]
      exact pow_le_pow_right₀ (by exact_mod_cast hl₁) (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d:ℝ)^(2*r)))
      (by positivity : 0 ≤ 2*(d:ℝ)^2)) (by exact le_of_eq (by ring))
  rw [sum_eq_single_of_mem 0 hz (by intro i _ hi; simp [D,hi]),hcard]
  simp only [D,if_true]
  linarith only [mul_lt_mul_of_pos_right hl (by positivity : 0 < (d:ℝ)^2)]

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.scalarBarrier_proof
