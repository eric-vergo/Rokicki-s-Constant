/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarry
import research.GapTailWitness

/-! # Concrete denominator exclusion from a modular gap block -/

namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries GapTailWitness

/-- The first prime in the modular block already excludes every positive
reduced denominator up to 560580 for the actual prime sum. -/
theorem denominator_gt_560580 {q : ℚ} (h : (q : ℝ) = primeSeries) : 560580 < q.den := by
  let n := Nat.count Nat.Prime 994471
  obtain ⟨z,hz⟩ := integral_gapTail h n
  obtain ⟨lo,hi⟩ := modularBlockEndpoints.1.2
  change _ < gapTail n - 6 at lo
  change gapTail n - 6 < _ at hi
  norm_num at lo hi
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hpos : 0 < z - 19*(q.den : ℤ) := by
    have hp := mul_pos hd (show 0 < gapTail n - 19 by linarith)
    exact_mod_cast (show (0 : ℝ) < z - 19*q.den by linarith)
  have hunit : (1 : ℤ) ≤ z - 19*q.den := by omega
  have hunit' : (1 : ℝ) ≤ z - 19*q.den := by exact_mod_cast hunit
  by_contra! hsmall
  have hs : (q.den : ℝ) ≤ 560580 := by exact_mod_cast hsmall
  nlinarith [mul_lt_mul_of_pos_left hi hd]

end RokickiConstant.GapCarry
