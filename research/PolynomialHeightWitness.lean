/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PolynomialHeightPrimeInput
import research.PolynomialHeightReflection
import Lean.Data.Json

/-! # Reading and checking the integer witnesses on the certified prime interval -/

open Finset Matrix Real

namespace RokickiConstant.Height

open Lean Elab Term Meta in
/-- Read the integer multipliers from a JSON literal. This elaborator produces only a list
of numerals. The kernel checks all mathematical properties of the list separately. -/
elab "heightMultipliers% " raw:term : term => do
  let .lit (.strVal s) ← elabTerm raw (some (mkConst ``String))
    | throwError "expected a JSON string literal"
  let data ← ofExcept (Json.parse s)
  let vals ← ofExcept (data.getObjValAs? (Array String) "multipliers_hex")
  let ns ← vals.toList.mapM fun value ↦ do
    let '0' :: 'x' :: chars := value.toList | throwError "expected a hexadecimal multiplier"
    if chars.isEmpty then throwError "empty multiplier"
    let mut n := 0
    for c in chars do
      if c.isDigit then n := 16*n + (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then n := 16*n + (c.toNat - 'a'.toNat + 10)
      else throwError "invalid hexadecimal digit"
    pure (mkNatLit n)
  mkListLit (mkConst ``Nat) ns

/-- Fixed-point scale for outward rounding of every power of the prime interval. -/
def powerScale : ℕ := 2 ^ (12288 + 64)

private def prefixScale : ℕ := 2 ^ 12288

/-- Lower and upper fixed-point bounds for the indicated power of the prime constant. -/
def powerLower (j : ℕ) : ℕ := primePrefix12288 ^ j * powerScale / prefixScale ^ j

def powerUpper (j : ℕ) : ℕ :=
  ((primePrefix12288 + 1) ^ j * powerScale + prefixScale ^ j - 1) / prefixScale ^ j

/-- Integer row with the given multiplier, rounded at the midpoint of each power interval. -/
def witnessMatrix (d : ℕ) (qs : List ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i j ↦ if j.val = 0 then (qs.getD i.val 0) else
    (((qs.getD i.val 0) * (powerLower j.val + powerUpper j.val) + powerScale) / (2 * powerScale) : ℕ)

/-- A parity inverse encoded by the bit mask of each row, with column zero in the low bit. -/
def parityMatrix (d : ℕ) (masks : List ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) (ZMod 2) :=
  fun i j ↦ if (masks.getD i.val 0).testBit j.val then 1 else 0

/-- The remaining concrete hypotheses consist entirely of finite integer arithmetic. -/
theorem excludesHeight_of_prime_witness (d H : ℕ) (qs masks : List ℕ)
    (hinv : parityMatrix d masks * (Int.castRingHom (ZMod 2)).mapMatrix (witnessMatrix d qs) = 1)
    (hr : ∀ i, (H : ℤ) * ∑ j, coordinateResidual (witnessMatrix d qs i 0)
      (witnessMatrix d qs i j) (powerLower j.val) (powerUpper j.val) powerScale < powerScale) :
    ExcludesHeight rokickiConstant d H := by
  have hp : 0 < prefixScale := by unfold prefixScale; positivity
  have ht : 0 < powerScale := by unfold powerScale; positivity
  have he : (primePrefix12288 : ℝ) / prefixScale ≤ rokickiConstant ∧
      rokickiConstant ≤ (primePrefix12288 + 1 : ℕ) / (prefixScale : ℝ) := by
    simpa only [prefixScale, Nat.cast_pow, Nat.cast_ofNat] using primePrefix12288_encloses
  apply excludesHeight_of_integer_checks hp ht (fun j ↦ powerLower j.val)
    (fun j ↦ powerUpper j.val) (witnessMatrix d qs) (det_ne_zero_of_inverse_mod_two _ _ hinv)
    _ _ _ hr he.1 he.2
  · intro i
    simp [witnessMatrix]
  · intro j
    exact Nat.div_mul_le_self _ _
  · intro j
    have hden : 0 < prefixScale ^ j.val := pow_pos hp _
    unfold powerUpper
    exact (Nat.le_mul_iff_le_left hden).mpr le_rfl

end RokickiConstant.Height
