/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GrowingThresholdTargets

/-! # Power - scale prime - count decoding from primes in short intervals -/

open Filter Real
namespace RokickiConstant.ErdosPrimeSeries

private theorem count_bins {A M W t : ℕ} (hl : t * W ≤ M)
    (hp : ∀ i < t, ∃ p : ℕ, p.Prime ∧ A + i * W < p ∧ p ≤ A + (i + 1) * W) :
    t ≤ (A + M).primeCounting - A.primeCounting := by
  have hh (i : ℕ) (hi : i ≤ t) : A.primeCounting + i ≤ (A + i * W).primeCounting := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨p,hp',ha,hb⟩ := hp i (by omega)
      have h₁ : (A + i * W).primeCounting ≤ Nat.count Nat.Prime p := Nat.count_monotone _ (by omega)
      have h₂ : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 1) :=
        Nat.count_strict_mono hp' (by omega)
      have h₃ := Nat.monotone_primeCounting hb
      have h₄ := ih (by omega)
      change Nat.count Nat.Prime (p + 1) ≤ _ at h₃
      omega
  have h₁ := hh t le_rfl
  have h₂ := Nat.monotone_primeCounting (Nat.add_le_add_left hl A)
  omega

private theorem eventually_power_room (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (k + 4 : ℝ) * D ≤ (2 ^ k : ℝ) ^ δ := by
  have hbase : 1 < (2:ℝ) ^ δ := Real.one_lt_rpow one_lt_two hδ
  have h := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hbase).bound
    (show 0 < 1 / (2 * D) by positivity)
  filter_upwards [h,eventually_ge_atTop 4] with k hk hk4
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (le_of_lt (zero_lt_one.trans hbase))] at hk
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (k:ℝ) δ,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk4
  change (k:ℝ) ≤ 1 / (2 * D) * ((2:ℝ) ^ δ) ^ k at hk
  have hh : (k:ℝ) * (2 * D) ≤ ((2:ℝ) ^ δ) ^ k := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hk
    exact hk
  nlinarith [mul_le_mul_of_nonneg_right hk' hD.le]

/-- Any fixed power-length interval theorem for one prime decodes every range h ≤ M ^ α
with (1 + α)θ < 1 and 0 ≤ α ≤ 1. -/
theorem powerThresholdDecoding_of_primeInPowerWindow {θ α : ℝ} (hθ : 0 ≤ θ)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hroom : (1 + α) * θ < 1)
    (hw : primeInPowerWindow θ) : powerThresholdDecoding α := by
  obtain ⟨C,hC,hwin⟩ := hw
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hwin
  let e := (1 + α) * θ
  have he : 0 ≤ e := mul_nonneg (by linarith) hθ
  let D := C * 3 ^ θ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hr := eventually_power_room D (1 - e) hD (by simpa [e] using sub_pos.mpr hroom)
  have htop := (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) one_lt_two)
  filter_upwards [hr,eventually_decodesThrough_of_bin_counts,
    htop (eventually_ge_atTop n₀)] with k hk hdecode hk0
  let M := 2 ^ k
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0:ℝ) < M := by linarith
  have hαM : 1 ≤ (M:ℝ) ^ α := Real.one_le_rpow hM' hα
  intro h hh
  have hh : (h:ℝ) ≤ (M:ℝ) ^ α := by simpa [M] using hh
  have hhm : (h:ℝ) ≤ M :=
    hh.trans ((Real.rpow_le_rpow_of_exponent_le hM' hα').trans_eq (Real.rpow_one _))
  apply hdecode h (by exact_mod_cast hhm)
  intro j hj
  let A := (j + 1) * M
  let B := (j + 2) * M
  have hB : (B:ℝ) ≤ 3 * (M:ℝ) ^ (1 + α) := by
    dsimp [B]
    push_cast
    rw [Real.rpow_add hpos,Real.rpow_one]
    have hj' : (j:ℝ) ≤ h := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ) + 2 ≤ 3 * (M:ℝ) ^ α by linarith) hpos.le]
  let W := ⌊C * (B:ℝ) ^ θ⌋₊ + 1
  have hW : (W:ℝ) ≤ D * (M:ℝ) ^ e := by
    have hbpow := Real.rpow_le_rpow (Nat.cast_nonneg B) hB hθ
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le] at hbpow
    have hb := Nat.floor_le (show 0 ≤ C * (B:ℝ) ^ θ by positivity)
    dsimp [D,W,e]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hbpow hC.le,Real.one_le_rpow hM' he]
  have hlen : (k + 4) * W ≤ M := by
    change (k + 4:ℝ) * D ≤ (2 ^ k:ℝ) ^ (1 - e) at hk
    have hMcast : (2 ^ k:ℝ) = (M:ℝ) := by simp [M]
    rw [hMcast] at hk
    have hprod := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hpos.le e)
    rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one] at hprod
    have hcast : (k + 4:ℝ) * (W:ℝ) ≤ M := by
      nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (k + 4:ℝ))]
    exact_mod_cast hcast
  have hcount := count_bins (A := A) hlen (fun i hi ↦ by
    let x := A + (i + 1) * W
    have hA : n₀ ≤ A := hk0.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < j + 1))
    have hx : x ≤ B := by
      have := (Nat.mul_le_mul_right W (show i + 1 ≤ k + 4 from hi)).trans hlen
      change (j + 1) * M + (i + 1) * W ≤ (j + 2) * M
      calc
        _ ≤ (j + 1) * M + M := Nat.add_le_add_left this _
        _ = (j + 2) * M := by ring
    obtain ⟨p,hp,hpx,hgap⟩ := hn₀ x (hA.trans (Nat.le_add_right _ _))
    refine ⟨p,hp,?_,hpx⟩
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast hx : (x:ℝ) ≤ B) hθ
    have hcw : C * (B:ℝ) ^ θ < (W:ℝ) := by
      dsimp [W]; push_cast; exact Nat.lt_floor_add_one _
    have hstrict : (A:ℝ) + (i:ℝ) * W < p := by
      dsimp [x] at hgap hpow
      push_cast at hgap hpow
      nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]
    exact_mod_cast hstrict)
  simpa only [A,thresholdIndex, M, Nat.add_one_mul] using hcount

/-- The published Baker–Harman–Pintz exponent gives every power below 19 / 21.
The analytic prime - window theorem is explicit on the project pin. -/
theorem powerThresholdDecoding_of_bhp (h : primeInPowerWindow (21 / 40))
    {α : ℝ} (ha : 0 ≤ α) (hb : α < 19 / 21) : powerThresholdDecoding α :=
  powerThresholdDecoding_of_primeInPowerWindow (by norm_num) ha (by linarith) (by linarith) h

/-- One fixed - prime window bound at each exponent above 7 / 12 gives the range α < 5 / 7. -/
theorem powerThresholdDecoding_of_seven_twelfths
    (h : ∀ θ : ℝ, 7 / 12 < θ → θ < 1 → primeInPowerWindow θ)
    {α : ℝ} (ha : 0 ≤ α) (hb : α < 5 / 7) : powerThresholdDecoding α := by
  have hp : 0 < 1 + α := by linarith
  have hlow : 7 / 12 < 1 / (1 + α) := (lt_div_iff₀ hp).mpr (by linarith)
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hlow
  have hu : 1 / (1 + α) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  apply powerThresholdDecoding_of_primeInPowerWindow (by linarith) ha (by linarith) _
    (h θ hθ (hθ'.trans_le hu))
  simpa [mul_comm] using (lt_div_iff₀ hp).mp hθ'

end RokickiConstant.ErdosPrimeSeries
