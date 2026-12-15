/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagWeighted
import research.PrimeLagShell
import research.PrimeLagEnergy

/-! # Transfer to both prime digits in every fixed logarithmic lag range -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg GapCarry

private theorem cost_at_width {n d B : ℕ} (hd : 0 < d) (hl : 257 ≤ log n)
    (hL : (d:ℝ) ≤ (log n)^B) (hn : (log n)^(B*2+2) ≤ n)
    (hp : (allPrime (3*n):ℝ) ≤ 6 * n * log n) :
    (lagWidth n d:ℝ) ≤ (log n)^(B*2+2) ∧
    ((oddPrime (2*n):ℝ) + lagWidth n d) * d^2 ≤ lagWidth n d * (n:ℝ) / 16 := by
  have hl' : 1 ≤ log n := by linarith
  obtain ⟨ha,hb⟩ := width_bounds hl' hd
  have hu : (lagWidth n d:ℝ) ≤ (log n)^(B*2+2) := by
    refine hb.trans ?_
    rw [pow_add,pow_mul]
    calc
      _ ≤ log n * ((log n)^B)^2 * log n := by gcongr
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ : (32:ℝ) * d^2 ≤ n := by
    refine le_trans ?_ (ha.trans (hu.trans hn))
    nlinarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  have h₃ : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₄ : n ≠ 0 := by rintro rfl; norm_num at hl
  have h₅ : oddPrime (2*n) ≤ allPrime (3*n) := h₃.monotone (by omega : 2*n+1 ≤ 3*n)
  have h₆ := (Nat.cast_le.mpr h₅).trans hp
  have hL' : 0 < log n := by linarith
  refine ⟨hu,?_⟩
  linarith only [h₁,mul_le_mul_of_nonneg_right h₆ (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (lagWidth n d)),
    show 0 ≤ (d:ℝ)^2 * n * log n by positivity]

theorem square_of_progressions (hv : lagProgressions) (hp : sixthProjection)
    (hm : weightedSquareLaw) : primeLagSquareLaw := by
  obtain ⟨V,hv,hs⟩ := hv
  obtain ⟨C,hC,hm⟩ := hm
  let c := 1 / (1024*C)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let B := ⌈A⌉₊
  have hz := ((hs (B*2)).const_mul 4).add ((log_power_small (B*2+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hp (B*2+2), hv,hm B,log_top.eventually_ge_atTop 257,
    log_power_le (B*2+2),log_power_le B,cutoff_top.eventually_ge_atTop 4,
    hz.eventually_le_const hc,prime_at_triple,eventually_gt_atTop 0]
      with n hw hq h hl hn hn' hr hz' hf hn₀ d hd hD a ha
  have hl' : 1 ≤ log n := by linarith
  have hL : (d:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl' (Nat.le_ceil _))
  have hx : (d:ℝ)^2 ≤ (log n)^(B*2) := by rw [pow_mul]; gcongr
  obtain ⟨hu,hbase⟩ := cost_at_width hd hl hL hn hf
  obtain ⟨R,hR,hr',hp'⟩ := hw _ (width_pos hl' hd) hu
  have hE := matches_of_weighted hC (width_pos hl' hd) hd hbase (h d hd hL R hR hr') hp'
  change c * n ≤ _ at hE
  have hd' : d ≤ n := by exact_mod_cast hL.trans hn'
  have hb := balance hr hd' ha hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at hz'
  have hsmall : 4 * ((d:ℝ)^2 * V n) + 2 * ((d:ℝ)^2 * d) ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hE,hsmall,mul_le_mul_of_nonneg_left hb (sq_nonneg (d:ℝ))]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.square_of_progressions
