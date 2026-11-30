/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdHorizon
import research.ThresholdPrefixCertificate

/-! # The exact horizon at modulus eight -/

open Finset
namespace RokickiConstant.ErdosPrimeSeries

private theorem floor_prefix_eight (a : ℕ) (ha : a ≤ 46) :
    ⌊(2 : ℝ) ^ a * ((primeSeries - bitSection 3) / 8)⌋ =
      5690123605722 / (2 : ℤ) ^ (46 - a) := by
  let v := (primeSeries - bitSection 3) / 8
  have h : (2 : ℝ) ^ a * v = (2 ^ 46 * v) / ((2 ^ (46 - a) : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [mul_right_comm, ← pow_add, show a + (46 - a) = 46 by omega]
  change ⌊(2 : ℝ) ^ a * v⌋ = _
  rw [h, Int.floor_div_natCast, threshold_collision_eight.2.2]
  norm_cast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Trial division and the 25 finite binary prefixes are checked by kernel reduction.
private theorem arithmetic_prefix_eight (h : Fin 25) :
    thresholdIndex 3 h ≤ 46 ∧
      (5690123605722 / (2 : ℤ) ^ (46 - thresholdIndex 3 h) =
        ∑ j ∈ range (h.val + 1), (2 : ℤ) ^ (thresholdIndex 3 h - thresholdIndex 3 j) ↔
        h.val < 24) := by
  revert h
  decide +kernel

/-- Exactly the first 24 prime-count markers can be recovered at depth three. -/
theorem decodingHorizon_three : decodingHorizon 3 = 24 := by
  have hi {a b : ℕ} (ha : a < b) (hb : b ≤ 24) :
      thresholdIndex 3 a < thresholdIndex 3 b := by
    calc
      _ < thresholdIndex 3 (a + 1) := first_threshold_collision_eight ⟨a, by omega⟩
      _ ≤ _ := Nat.monotone_primeCounting (Nat.mul_le_mul_right _ (by omega))
  have hd (h : ℕ) (hh : h < 25) : decodesThrough 3 h ↔ h < 24 := by
    obtain ⟨hla, hw⟩ := arithmetic_prefix_eight ⟨h, hh⟩
    unfold decodesThrough
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    rw [floor_prefix_eight _ hla]
    exact ⟨fun hc ↦ hw.mp hc.2, fun hc ↦ ⟨fun _ _ _ hb hab ↦ hi hab
      (le_trans hb (by omega)), hw.mpr hc⟩⟩
  obtain ⟨⟨hs, hf⟩, _⟩ := decodingHorizon_spec 3
  by_contra! hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hf ((hd _ (by omega)).mpr h)
  · have := (hd 24 (by decide)).mp (hs 24 h)
    omega

end RokickiConstant.ErdosPrimeSeries

#print axioms RokickiConstant.ErdosPrimeSeries.decodingHorizon_three
