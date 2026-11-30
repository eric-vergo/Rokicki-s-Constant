/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseSixResidues
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # A quadratic-quality dyadic fraction which is not an ordinary convergent -/

open Finset Real
namespace RokickiConstant.Stammer

private theorem sixPrefix_six : sixPrefix 6 = 8028 := by
  let ps := [3,5,7,11,13,17]
  have hc : ∀ j : Fin 6, (ps[j.val]!:ℕ).Prime ∧
      Nat.count Nat.Prime (ps[j.val]!) = j.val+1 := by decide +kernel
  have hd {j : ℕ} (hj : j<6) : rokickiDigit j = if ps[j]!%4=3 then 1 else 0 := by
    obtain ⟨hp,hi⟩ := hc ⟨j,hj⟩
    have he := Nat.nth_count hp
    rw [hi] at he
    simp [rokickiDigit,he]
  unfold sixPrefix
  calc
    _ = ∑ j ∈ range 6, (if ps[j]!%4=3 then 1 else 0)*6^(6-1-j) := by
      exact sum_congr rfl fun j hj ↦ by rw [hd (mem_range.mp hj)]
    _ = 8028 := by decide +kernel

private theorem reciprocal_step {x l r : ℝ} {k : ℤ} (hx : x ∈ Set.Icc l r)
    (hk : (k:ℝ)<l) (hr : r < k+1) :
    ⌊x⌋=k ∧ (Int.fract x)⁻¹ ∈ Set.Icc ((r-k)⁻¹) ((l-k)⁻¹) := by
  have hf := Int.floor_eq_iff.mpr ⟨hk.le.trans hx.1,hx.2.trans_lt hr⟩
  refine ⟨hf,?_⟩
  rw [Int.fract,hf]
  exact ⟨inv_anti₀ (sub_pos.mpr (hk.trans_le hx.1)) (by linarith [hx.2]),
    inv_anti₀ (sub_pos.mpr hk) (by linarith [hx.1])⟩

private theorem floor_le_convergent (x : ℝ) (n : ℕ) : (⌊x⌋:ℚ) ≤ x.convergent n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h := ih (Int.fract x)⁻¹
    have hz := Int.floor_nonneg.mpr (inv_nonneg.mpr (Int.fract_nonneg x))
    rw [convergent_succ]
    exact le_add_of_nonneg_right (inv_nonneg.mpr ((by exact_mod_cast hz : (0:ℚ)≤(⌊(Int.fract x)⁻¹⌋:ℤ)).trans h))

private theorem step_back {x : ℝ} {k : ℤ} {p : ℚ} (h : ⌊x⌋=k) (hne : (k:ℚ) ≠ p)
    (hc : ∃ n, x.convergent n=p) : ∃ n, ((Int.fract x)⁻¹).convergent n=(p-k)⁻¹ := by
  obtain ⟨n,hn⟩ := hc
  cases n with
  | zero => exact (hne (by simpa [h] using hn)).elim
  | succ n =>
    rw [convergent_succ,h] at hn
    exact ⟨n,by rw [← hn]; simp⟩

/-- The six actual odd-prime digits certify both quadratic accuracy and the failure of
ordinary continued-fraction convergence for the reduced fraction 11/64. -/
theorem eleven_sixtyfourths :
    |rokickiConstantBase 6-(11/64:ℝ)| < 1/(64:ℝ)^2 ∧
    ∀ n, (rokickiConstantBase 6).convergent n ≠ (11/64:ℚ) := by
  set x := rokickiConstantBase 6
  have h := sixPrefix_add_tail 6
  rw [sixPrefix_six] at h
  have ht := CrossBase.expansionTail_rokickiDigit_mem_Icc (b:=6) (by decide) 6
  change _ * x = _ at h
  norm_num at h ht
  have hx : x ∈ Set.Icc (8028/46656:ℝ) (40141/233280) := by
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
  have ⟨h₀,hx₁⟩ := reciprocal_step (k:=0) hx (by norm_num) (by norm_num)
  have ⟨h₁,hx₂⟩ := reciprocal_step (k:=5) hx₁ (by norm_num) (by norm_num)
  have ⟨h₂,hx₃⟩ := reciprocal_step (k:=1) hx₂ (by norm_num) (by norm_num)
  have ⟨h₃,hx₄⟩ := reciprocal_step (k:=4) hx₃ (by norm_num) (by norm_num)
  have ⟨h₄,_⟩ := reciprocal_step (k:=3) hx₄ (by norm_num) (by norm_num)
  intro n hn
  have a₁ := step_back h₀ (by norm_num : (0:ℚ)≠11/64) ⟨n,hn⟩
  have a₂ := step_back h₁ (by norm_num : (5:ℚ)≠64/11) (by norm_num at a₁ ⊢; exact a₁)
  have a₃ := step_back h₂ (by norm_num : (1:ℚ)≠11/9) (by norm_num at a₂ ⊢; exact a₂)
  have a₄ := step_back h₃ (by norm_num : (4:ℚ)≠9/2) (by norm_num at a₃ ⊢; exact a₃)
  obtain ⟨i,hi⟩ := a₄
  have hlow := floor_le_convergent (Int.fract (Int.fract (Int.fract (Int.fract x)⁻¹)⁻¹)⁻¹)⁻¹ i
  rw [h₄,hi] at hlow
  norm_num at hlow

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.eleven_sixtyfourths
