/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimorialWheel
import RokickiConstantPNT.DigitDensity

/-! # Prime number theorem normalization of the primorial wheel error -/

open Real Filter Topology
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

/-- The first skipped square sets the logarithmic accuracy of the primorial wheel. -/
theorem primorialRate_proof : primorialRate := by
  let p (n : ℕ) := Nat.nth Nat.Prime n
  let P (n : ℕ) : ℝ := p n
  let k (n : ℕ) := Nat.count Nat.Prime (p n ^ 2)
  let w (n : ℕ) := 2 * log (P n) / P n ^ 2
  let C := 10 + 4 / log 2
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht := hmono.tendsto_atTop
  have ht' : Tendsto P atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hsq : Tendsto (fun n ↦ p n ^ 2) atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht
  have hmain : Tendsto (fun n ↦ (k n : ℝ) * w n) atTop (𝓝 1) := by
    have h := (PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl
      (by decide) one_pos).comp hsq
    simpa [PNT.classCount, Nat.count_eq_card_filter_range, k, w, P, Real.log_pow,
      Function.comp_def, Nat.mod_one, mul_div_assoc] using h
  have herr : Tendsto (fun n ↦ C * P n * w n) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht').const_mul (C * 2)
    simp only [mul_zero] at h
    apply h.congr
    intro n
    have hp : 0 < P n := by dsimp [P,p]; exact_mod_cast (Nat.prime_nth_prime n).pos
    dsimp [w]; field_simp
  have hbound (n : ℕ) :
      k n - C * P n ≤ -log (primorialSurplus n) / log 2 ∧
        -log (primorialSurplus n) / log 2 ≤ k n + C * P n := by
    have hp : 2 ≤ P n := by dsimp [P,p]; exact_mod_cast (Nat.prime_nth_prime n).two_le
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < P n)
    have hn : (n : ℝ) ≤ P n := by dsimp [P]; exact_mod_cast hmono.id_le n
    have hnk : n < k n := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
      (show p n < p n ^ 2 by have := (Nat.prime_nth_prime n).two_le; dsimp [p]; nlinarith)
    have he : (sharedGaps n : ℝ) + n + 1 = k n := by
      exact_mod_cast (show sharedGaps n + n + 1 = k n by change k n - n - 1 + n + 1 = k n; omega)
    obtain ⟨hl,hu⟩ := primorial_log_bounds n
    change (sharedGaps n : ℝ) - (7 + 4 * log (P n) / log 2) ≤ _ at hl
    have hh : 0 < log 2 := Real.log_pos (by norm_num)
    have hv : 4 * log (P n) / log 2 ≤ (4 / log 2) * P n := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hh.le
    dsimp only [C]
    constructor
    · linarith
    · nlinarith [mul_nonneg (by positivity : 0 ≤ 4 / log 2) (by linarith : 0 ≤ P n)]
  have hw (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    have hp : 1 ≤ P n := by dsimp [P,p]; exact_mod_cast (Nat.prime_nth_prime n).pos
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hp)) (sq_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hmain.sub herr) (by simpa using hmain.add herr)
  · intro n
    simpa [sub_mul, w, mul_div_assoc] using mul_le_mul_of_nonneg_right (hbound n).1 (hw n)
  · intro n
    simpa [add_mul, w, mul_div_assoc] using mul_le_mul_of_nonneg_right (hbound n).2 (hw n)

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.primorialRate_proof
