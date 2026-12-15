/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMomentTargets
import research.PrimeLagAtom

/-! # Bounded average of the loss for two distinct offsets -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
open PrimeTupleSelberg

private theorem dist_sum {H x : ℕ} (hx : x ∈ Ioc 0 H) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ y ∈ Ioc 0 H, (if x ≠ y then f (Nat.dist x y) else 0) ≤ 2 * ∑ v ∈ Ioc 0 H, f v := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have h (y) : (if x ≠ y then f (Nat.dist x y) else 0) =
      (if y < x then f (x-y) else 0) + if x < y then f (y-x) else 0 := by
    rcases lt_trichotomy x y with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le,Nat.dist_eq_sub_of_le h.le]
    · simp [h]
    simp [h,h.ne',not_lt.mpr h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,← sum_filter,two_mul]
  refine add_le_add (sum_injection (fun y ↦ x-y) ?_ ?_ (fun v _ ↦ hf v) (fun _ _ ↦ le_rfl))
    (sum_injection (fun y ↦ y-x) ?_ ?_ (fun v _ ↦ hf v) (fun _ _ ↦ le_rfl))
  · intro y hy
    simp only [mem_filter,mem_Ioc] at hy ⊢
    omega
  · intro y hy z hz h
    change x-y = x-z at h
    simp only [mem_coe,mem_filter,mem_Ioc] at hy hz
    omega
  · intro y hy
    simp only [mem_filter,mem_Ioc] at hy ⊢
    omega
  intro y hy z hz h
  change y-x = z-x at h
  simp only [mem_coe,mem_filter,mem_Ioc] at hy hz
  omega

private theorem triple_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ a^3 + b^3 + c^3 := by
  let M := max a (max b c)
  have h₁ : a ≤ M := le_max_left ..
  have h₂ : b ≤ M := (le_max_left ..).trans (le_max_right ..)
  have h₃ : c ≤ M := (le_max_right ..).trans (le_max_right ..)
  have h₀ := ha.trans h₁
  refine (mul_le_mul (mul_le_mul h₁ h₂ hb h₀) h₃ hc (by positivity)).trans ?_
  rcases max_choice a (max b c) with h|h
  · change M = _ at h
    rw [h]
    nlinarith only [show 0 ≤ b^3 by positivity,show 0 ≤ c^3 by positivity]
  change M = _ at h
  rw [h]
  rcases max_choice b c with h|h <;> rw [h] <;>
    nlinarith only [show 0 ≤ a^3 by positivity,show 0 ≤ b^3 by positivity,
      show 0 ≤ c^3 by positivity]

theorem two_loss (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ,
    twoOffsets (Ioc 0 H) (fun x y ↦ tripleLoss (x*y*Nat.dist x y)^k) ≤ C * H^2 := by
  obtain ⟨C,hC,h⟩ := lossMoments_proof (k*3)
  refine ⟨4*C,by positivity,fun H ↦ ?_⟩
  let f (x : ℕ) := tripleLoss x^(k*3)
  have hp (x) : 0 ≤ f x := pow_nonneg (loss_nonneg _) _
  let J := Ioc 0 H
  have hu (x) (hx : x ∈ J) :
      (∑ y ∈ J, if x ≠ y then tripleLoss (x*y*Nat.dist x y)^k else 0) ≤
        (H:ℝ)*f x + 3*(C*H) := by
    refine le_trans (b := ∑ y ∈ J, (f x + f y +
      if x ≠ y then f (Nat.dist x y) else 0)) (sum_le_sum fun y hy ↦ ?_) ?_
    · by_cases hxy : x ≠ y
      · have h₁ := (mem_Ioc.mp hx).1
        have h₂ := (mem_Ioc.mp hy).1
        have h₃ : 0 < Nat.dist x y := by unfold Nat.dist; omega
        have ht := (loss_mul (Nat.mul_pos h₁ h₂) h₃).trans
          (mul_le_mul_of_nonneg_right (loss_mul h₁ h₂) (loss_nonneg _))
        rw [if_pos hxy,if_pos hxy]
        refine (pow_le_pow_left₀ (loss_nonneg _) ht k).trans ?_
        rw [mul_pow,mul_pow]
        unfold f
        rw [pow_mul,pow_mul,pow_mul]
        exact triple_le (pow_nonneg (loss_nonneg _) _) (pow_nonneg (loss_nonneg _) _)
          (pow_nonneg (loss_nonneg _) _)
      rw [if_neg hxy,if_neg hxy,add_zero]
      exact add_nonneg (hp x) (hp y)
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,show J.card = H by simp [J]]
    have hu := dist_sum hx hp
    have hh : ∑ y ∈ J, f y ≤ C*H := h H
    change _ + (∑ y ∈ J, if x ≠ y then f (Nat.dist x y) else 0) ≤ _
    linarith only [hu,hh]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,show J.card = H by simp [J]]
  have hh : ∑ y ∈ J, f y ≤ C*H := h H
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) H)]

end RokickiConstant.MarkedMoments.Lag.Band
