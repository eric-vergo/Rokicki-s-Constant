/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDensity
import research.PowerScale
import research.PrimeKernelLower

/-! # Uniform excursions of the centered prime race in dyadic shells -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments

private theorem main_minus_cost {X H L A N E : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (hl : 0 < L) (ha : 1/(4*L) ≤ A) (hn : X/(2*L) ≤ N) (he : E ≤ H*X/(16*L^2)) :
    H * X * A / (4*L) ≤ N * (H*A) - E := by
  have hp : 0 ≤ A := (by positivity : 0 ≤ 1/(4*L)).trans ha
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right hn (mul_nonneg hh hp)) he)
  rw [div_le_iff₀ (by positivity)] at ha
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hh hx)]

/-- Truncating the height interval costs only the fixed density factor K.
In particular the support can be cut off at a prescribed prime index. -/
theorem scaled_excursion (h : primeKernelLowerLaw) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, X ≤ Z → Z ≤ 2*X → ∀ m : ℝ, |m| ≤ 1 →
      X / (2 * (K * log X)) ≤ centeredCount X Z m → ∃ x < 2 * X,
      (X : ℝ) ^ (1/3 : ℝ) ≤
        2048 * K^3 * log X ^ 16 * (primeSegment X Z (powerWidth X) x m)^2 := by
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨ht,hs⟩ := scaled_width K hK'
  filter_upwards [eventually_ge_atTop 4, hs C hC,
    ht.eventually powerDensityLaw_proof] with X hx hscale hd' Z hz hz' m hm hn
  let H := powerWidth X
  obtain ⟨hh,hcube,hx',hq,hw,he⟩ := hscale
  have hl : 0 < log X := log_pos (by exact_mod_cast (by omega : 1 < X))
  have ha : 1 / (4 * (K * log X)) ≤ primeMass H := by
    refine le_trans ?_ hd'.1
    have hle : H ≤ X := by change 2 * H < X at hx'; omega
    have hH : (1 : ℝ) < H := by exact_mod_cast (show 1 < H from hh)
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (log_pos hH))
    exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity) (Nat.cast_le.mpr hle)).trans
      (le_mul_of_one_le_left hl.le hK))
      (by norm_num)
  have hx₀ : 3 ≤ X := by omega
  have hz₀ : (X:ℝ) ≤ Z := by exact_mod_cast hz
  have hz₁ : (Z:ℝ) ≤ 2 * X := by exact_mod_cast hz'
  have hzpos : (0:ℝ) < Z := lt_of_lt_of_le (by positivity) hz₀
  have hz₂ : 0 < log Z := hl.trans_le (log_le_log (by positivity) hz₀)
  have hk := h X Z H m hx₀ hz (by omega) hh hx'
    (hq.trans (sqrt_le_sqrt hz₀)) hm
  have he' : 2 * sqrt (2 * H) * ((2 * (C * primitiveScale Z (8 * (H:ℝ))) +
      2 * sqrt Z * log Z * (8 * (H:ℝ))^2) / log X) ≤ powerCost C X H := by
    dsimp only [powerCost, primitiveScale]
    have hl₂ := hz₂.trans_le (log_le_log (by positivity) hz₁)
    gcongr
  have hmix : H * (X : ℝ) * primeMass H / (4 * (K * log X)) ≤
      ∑ ℓ ∈ testPrimes H, primeKernel X Z H ℓ m := by
    push_cast at hk
    exact (main_minus_cost (Nat.cast_nonneg _) (Nat.cast_nonneg _) (mul_pos hK' hl)
      ha hn (he'.trans he)).trans hk
  obtain ⟨x,hx₁,hseg⟩ := finiteExcursion_at hx₀ hz' hh hcube (mul_pos hK' hl) ha hmix
  refine ⟨x,hx₁,hw.trans ?_⟩
  change 2 * (H : ℝ) * log X ^ 13 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hseg (pow_nonneg hl.le 13)]

theorem powerExcursion_of_kernel (h : primeKernelLowerLaw) : powerExcursionLaw := by
  filter_upwards [scaled_excursion h (le_refl 1), powerDensityLaw_proof] with X hx hd m hm
  simpa using hx (2*X) (by omega) le_rfl m hm (by simpa using hd.2 m hm)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.powerExcursion_of_kernel
