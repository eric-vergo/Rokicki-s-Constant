/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighWidthTargets
import research.PrimeLagHighProjection
import research.PrimeLagBandWidth

/-! # One physical window supplies the margin and the weighted moment -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter GapCarry PrimeTupleSelberg

variable {r : ℕ}

private theorem physical_width {A B d n : ℕ} (hb : 0 < B) (hl : (B:ℝ)+1 ≤ log n)
    (hd : 0 < d) (hu : (d:ℝ) ≤ (log n)^A) :
    let H := ⌈(B:ℝ)*d^2*log n⌉₊
    0 < H ∧ (H:ℝ) ≤ (log n)^(A*2+2) ∧ H + log n ≤ ((B:ℝ)+2)*d^2*log n := by
  intro H
  have h₁ : 1 ≤ log n := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have h₂ : 1 ≤ (d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
  have h₃ : log n ≤ (d:ℝ)^2*log n := le_mul_of_one_le_left (zero_le_one.trans h₁) h₂
  have hH : (H:ℝ) ≤ ((B:ℝ)+1)*d^2*log n := by
    have hL := zero_lt_one.trans_le h₁
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (B:ℝ)*d^2*log n)).le.trans ?_
    linarith only [h₁,h₃]
  have hp := zero_lt_one.trans_le h₁
  refine ⟨Nat.ceil_pos.mpr (by positivity),hH.trans ?_,by linarith only [hH,h₃]⟩
  rw [pow_add,pow_mul]
  calc
    _ ≤ log n * ((log n)^A)^2 * log n := by gcongr
    _ = _ := by ring

theorem sized_of_window {κ : ℝ} {B : ℕ} (hκ : 0 < κ) (hb : 0 < B) (hb' : 14 ≤ B*κ)
    (hp : ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (log n)^A →
      κ * H * n ≤ projection n H (windowTest n H (level r n) 20))
    (hw : windowLaw r) : sized r B κ := by
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨C*((B:ℝ)+2)^r,by positivity,fun A ↦ ?_⟩
  filter_upwards [hp (A*2+2),hw (A*2+2),log_top.eventually_ge_atTop ((B:ℝ)+1),
    log_power_le (A*2+2),prime_at_triple,eventually_gt_atTop 0]
    with n he hm hl hu hn hn' d hd hD H T
  have h₁ : 1 ≤ log n := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hL := zero_lt_one.trans_le h₁
  obtain ⟨hh,hH,hs⟩ := physical_width hb hl hd hD
  refine ⟨hh,?_,he H hh hH,?_⟩
  · have h : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hz : oddPrime (2*n) ≤ allPrime (3*n) := h.monotone (by omega : 2*n+1 ≤ 3*n)
    have hz' := (Nat.cast_le.mpr hz).trans hn
    have hh' := (hH.trans hu).trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) h₁)
    have h₃ : (B:ℝ)*d^2*log n ≤ H := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hz' hh') (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (d:ℝ)^2*log n*n),
      mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ κ*n)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log n)^r)
  exact (hm H hH).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hs r)
    (by positivity : 0 ≤ C*H*n)).trans_eq (by rw [mul_pow,mul_pow,pow_mul (d:ℝ) 2 r]; ring))


theorem sized_of_progressions (hr : 2 ≤ r) (hb : lagProgressions) : sizedLaw r := by
  have hκ : 0 < share r / 16 := div_pos (share_pos hr) (by norm_num)
  have he : ((112896*r:ℕ):ℝ) * (share r / 16) = 14 := by
    have hp : 0 < (r:ℝ) := by positivity
    unfold share
    push_cast
    field_simp
    ring
  exact sized_of_window hκ (by positivity : 0 < 112896*r) he.ge
    (retains_of_anchor hr (rate_of_progressions hr hb (by omega)))
    (windowLaw_of_progressions hr hb)

theorem evenInput_of_sized (hr : 2 ≤ r) (h : sizedLaw r) : evenInput r := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨112896*r,by positivity,share r / 16,C,div_pos (share_pos hr) (by norm_num),hC,h⟩

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.sized_of_progressions
