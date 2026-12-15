/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketCollisionTargets
import research.GapCarryMean

/-! # Upward-biased truncation on a rational grid -/

open Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem packetBase_pos (N : ℕ) : 0 < packetBase N := by unfold packetBase; positivity

private theorem grid_margin {b B : ℕ} (hb : 0 < b) (hB : b < B)
    {z : ℤ} {y : ℝ} (hy : b*y = z) : y+1/B < (⌊y⌋₊:ℝ)+1 := by
  have hh : (z:ℝ) < b*((⌊y⌋₊:ℝ)+1) := hy ▸
    mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) (Nat.cast_pos.mpr hb)
  have hu : z+1 ≤ (b:ℤ)*((⌊y⌋₊:ℤ)+1) :=
    Int.add_one_le_of_lt (by exact_mod_cast hh)
  have hv : (z:ℝ)+1 ≤ b*((⌊y⌋₊:ℝ)+1) := by exact_mod_cast hu
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) b)
  have ht : (b:ℝ)/B < 1 := (div_lt_one (Nat.cast_pos.mpr (hb.trans hB))).mpr (by exact_mod_cast hB)
  rw [mul_add,hy,mul_one_div]
  linarith

/-- Equality is allowed at the truncation threshold and at an integer true tail. -/
theorem roundedPacket_exact {q : ℚ} (hq : (q:ℝ) = primeSeries) {N i : ℕ}
    (hb : q.den < packetBase N) (ht : gapTail (i+packetDepth N) ≤ (packetBase N:ℝ)^3) :
    roundedPacket N i = ⌊gapTail i⌋₊ := by
  let B := (packetBase N : ℝ)
  have hp : 0 < B := Nat.cast_pos.mpr (packetBase_pos N)
  have hd : (2:ℝ)^packetDepth N = B^4 := by
    unfold B packetBase packetDepth
    push_cast
    rw [← pow_mul,mul_comm]
  have ha := blockNumerator_add_gapTail i (packetDepth N)
  rw [hd] at ha
  obtain ⟨z,hz⟩ := integral_gapTail hq i
  have hh := grid_margin q.pos hb hz
  have hy := gapTail_positive (i+packetDepth N)
  unfold roundedPacket
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  push_cast
  have hp₀ := packetBase_pos N
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · rw [le_div_iff₀ (by positivity)]
    change _ * B^4 ≤ _ + B^3
    change _ ≤ B^3 at ht
    linarith only [ht,ha,mul_le_mul_of_nonneg_right
      (Nat.floor_le (gapTail_positive i).le) (show 0 ≤ B^4 by positivity)]
  · rw [div_lt_iff₀ (by positivity)]
    change _+B^3 < _*B^4
    change gapTail i + 1/B < _ at hh
    have he : (1/B)*B^4 = B^3 := by field_simp
    linarith only [ha,hy,he,mul_lt_mul_of_pos_right hh (show 0 < B^4 by positivity)]

end RokickiConstant.GapCarry
