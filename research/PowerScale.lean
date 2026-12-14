/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerCost

/-! # Rounding the test width and absorbing all losses -/

open Filter Real Topology
namespace RokickiConstant.MarkedMoments

private theorem width_bounds :
    ∀ᶠ X : ℕ in atTop,
      let H := (powerWidth X : ℝ)
      let S := (X : ℝ) ^ (1/6 : ℝ)
      8 ≤ log X ∧ 1 ≤ S ∧ S^6 = X ∧ S^2 = (X : ℝ) ^ (1/3 : ℝ) ∧
        log X ^ 12 ≤ H ∧ H * log X ^ 13 ≤ S^2 ∧ S^2 ≤ 2 * H * log X ^ 13 := by
  have ht : Tendsto (fun X : ℕ ↦ log X ^ 13 / (X : ℝ) ^ (1/6 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop ((13 : ℕ) : ℝ)
        (by norm_num : (0 : ℝ) < 1/6)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (8 : ℝ))] with X hx ht hl
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < X := by linarith
  change 8 ≤ log X at hl
  have hl₁ : 1 ≤ log X := by linarith
  let S := (X : ℝ) ^ (1/6 : ℝ)
  have hs : 1 ≤ S := Real.one_le_rpow hx' (by norm_num)
  have hs' : 0 < S := by linarith
  have he : S^2 = (X : ℝ) ^ (1/3 : ℝ) := by
    unfold S
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
    norm_num
  have hx₆ : S^6 = X := by
    unfold S
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
    norm_num
  refine ⟨hl, hs, hx₆, he, ?_⟩
  have hs₁ : log X ^ 13 ≤ S := by simpa using (div_le_iff₀ hs').mp ht
  have hlarge : log X ^ 13 ≤ S^2 / log X ^ 13 := by
    rw [le_div_iff₀ (by positivity), ← sq]
    exact pow_le_pow_left₀ (by positivity) hs₁ _
  have he' : (powerWidth X : ℝ) ≤ S^2 / log X ^ 13 := by
    rw [he]
    exact Nat.floor_le (by positivity)
  have ht' : S^2 / log X ^ 13 < (powerWidth X : ℝ) + 1 := by
    rw [he]
    exact Nat.lt_floor_add_one _
  have hlow : log X ^ 12 ≤ powerWidth X := by
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ log X ^ 12 by positivity)
    linarith [one_le_pow₀ hl₁ (n := 12)]
  refine ⟨hlow, (le_div_iff₀ (by positivity)).mp he', ?_⟩
  apply (div_le_iff₀ (by positivity)).mp
  linarith [one_le_pow₀ hl₁ (n := 12)]

theorem scaled_width (K : ℝ) (hK : 0 < K) :
    Tendsto powerWidth atTop atTop ∧
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,
      let H := powerWidth X
      2 ≤ H ∧ 4 * H^3 ≤ X ∧ 2 * H < X ∧ ((8 * H : ℕ) : ℝ) ≤ sqrt X ∧
      (X : ℝ) ^ (1/3 : ℝ) ≤ 2 * H * log X ^ 13 ∧
      powerCost C X H ≤ (H : ℝ) * X / (16 * (K * log X) ^ 2) := by
  have ht : Tendsto (fun X : ℕ ↦ log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto powerWidth atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply tendsto_atTop_mono' atTop _ ht
    filter_upwards [width_bounds] with X hx
    have hh := hx.2.2.2.2.1
    exact (le_self_pow₀ (by linarith [hx.1]) (by decide : 12 ≠ 0)).trans hh
  refine ⟨hw, ?_⟩
  intro C hc
  filter_upwards [width_bounds, hw.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (64 * (32000*C + 512) * K^2)),
    eventually_ge_atTop 1] with X hx hh hcl hx'
  obtain ⟨hl,hs,he₆,he₂,ha,hb,hc'⟩ := hx
  let S := (X : ℝ) ^ (1/6 : ℝ)
  let H := powerWidth X
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hx'
  have h₁ : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hl₁ : 1 ≤ log X := by linarith
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have h₈ : 8 * (H : ℝ) ≤ S^2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ hl₁ (by decide : 13 ≠ 0)))
      h₁.le).trans hb
  have hcube : 4 * H^3 ≤ X := by
    have hp := pow_le_pow_left₀ (by positivity) h₈ 3
    have he : 4 * (H : ℝ)^3 ≤ X := by linarith [pow_nonneg h₁.le 3]
    exact_mod_cast he
  refine ⟨hh, hcube, ?_, ?_, by rwa [← he₂], ?_⟩
  · have hu := Nat.le_self_pow (by decide : 3 ≠ 0) H
    change 2 * H < X
    omega
  · rw [le_sqrt (by positivity) (by positivity)]
    push_cast
    have hp := pow_le_pow_left₀ (by positivity) h₈ 2
    have hS : S^4 ≤ S^6 := pow_le_pow_right₀ hs (by decide)
    change (8 * (H : ℝ))^2 ≤ _
    linarith
  · have ha' : log X ^ 6 ≤ sqrt H := by
      rw [le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact ha
    have hb' : sqrt H * log X ^ 6 ≤ S := by
      apply (sq_le_sq₀ (by positivity) hs'.le).mp
      rw [mul_pow, sq_sqrt h₁.le, ← pow_mul]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hl₁ (by decide : 6*2 ≤ 13)) h₁.le).trans hb
    simpa only [sq_sqrt h₁.le] using
      powerCost_le_scaled hK hx₁ hs' he₆ (sqrt_pos.mpr h₁) hl₁ ha' hb' hc hcl

theorem powerScaleLaw_proof : powerScaleLaw := by
  obtain ⟨ht,h⟩ := scaled_width 1 zero_lt_one
  refine ⟨ht, fun C hc ↦ ?_⟩
  filter_upwards [h C hc] with X hx
  obtain ⟨ha,hb,hd,he,hf,hg⟩ := hx
  exact ⟨ha,hb,hd,he.trans (sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) X])),
    hf, by simpa using hg⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.powerScaleLaw_proof
