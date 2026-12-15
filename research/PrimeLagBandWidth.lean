/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWindow
import research.PrimeLagBandParameterTargets

/-! # From uniform physical widths to the required prime-index margin -/

open Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Band
open GapCarry PrimeTupleSelberg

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

theorem works_of_window {κ : ℝ} {B : ℕ} (hκ : 0 < κ) (hb : 0 < B) (hb' : 14 ≤ B*κ)
    (hp : retains κ) (hw : windowFourthLaw) : works B κ := by
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨C*((B:ℝ)+2)^2,by positivity,fun A ↦ ?_⟩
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
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (log n)^2)
  exact (hm H hH).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hs 2)
    (by positivity : 0 ≤ C*H*n)).trans_eq (by ring))

theorem input_of_works {κ : ℝ} {B : ℕ} (hκ : 0 < κ) (hb : 0 < B) (h : works B κ) :
    bandInput := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨20,B,by decide,hb,κ,C,hκ,hC,fun A ↦ ?_⟩
  filter_upwards [h A] with n he d hd hD y H T
  have hy : y = depth n := by
    unfold y depth
    norm_num
  have hT : T = windowTest n H (depth n) 20 := by unfold T; rw [hy]
  rw [hT]
  exact he d hd hD

theorem input_of_window (hp : projectionLaw) (hw : windowFourthLaw) : bandInput := by
  obtain ⟨κ,hκ,hp⟩ := hp
  obtain ⟨B,hB⟩ := exists_nat_gt (14/κ)
  have hb : 0 < B := by exact_mod_cast (show (0:ℝ) < B from (by positivity : 0 < 14/κ).trans hB)
  exact input_of_works hκ hb (works_of_window hκ hb ((div_lt_iff₀ hκ).mp hB).le hp hw)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.input_of_window
