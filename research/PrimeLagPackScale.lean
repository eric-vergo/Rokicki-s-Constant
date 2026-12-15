/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackTargets
import research.PrimeLagScale

/-! # Controlling both digit counts uniformly after multiplication by the lag factor -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

theorem small_balance (hb : lagProgressions) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (log n)^A →
      ∀ u d a : ℕ, u ≤ D → d ≤ D → a ≤ 1 →
      32 * D * (u:ℝ)^ε * (lagMatches n d + 2*d : ℕ) ≤
        64 * D * (u:ℝ)^ε * lagCount n d a + c*n := by
  obtain ⟨V,hV,hs⟩ := hb
  let B := ⌈max A (A*ε)⌉₊
  have ht := ((hs (B+B)).const_mul 64).add ((log_power_small (B+B+B)).const_mul 96)
  simp only [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually_le_const hc,hV,log_top.eventually_ge_atTop 1,log_power_le B,
    cutoff_top.eventually_ge_atTop 4,eventually_gt_atTop 0] with n h hq hl hp hr hn D hD u d a hu hd ha
  have hL := zero_lt_one.trans_le hl
  have hw : (D:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl ((le_max_left _ _).trans (Nat.le_ceil _)))
  have hw' : (u:ℝ)^ε ≤ (log n)^B := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hu).trans hD) he.le).trans ?_
    rw [← Real.rpow_mul hL.le]
    exact Real.rpow_le_rpow_of_exponent_le hl ((le_max_right _ _).trans (Nat.le_ceil _))
  have hd' : (d:ℝ) ≤ (log n)^B := (Nat.cast_le.mpr hd).trans hw
  have hq' := balance hr (by exact_mod_cast hd'.trans hp : d ≤ n) ha hq
  have hv : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add,pow_add,pow_add] at h
  have h₁ : 64 * (D * (u:ℝ)^ε * V n) + 96 * (D * (u:ℝ)^ε * d) ≤ c*n := by
    refine le_trans ?_ h
    gcongr
  push_cast
  linarith only [h₁,mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (D:ℝ)*(u:ℝ)^ε)]

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.small_balance
