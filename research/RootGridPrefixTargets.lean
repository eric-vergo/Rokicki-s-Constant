/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Decoding
import Mathlib.Data.Nat.Log

/-! # Binary blocks forced by quadratic grid approximations -/

open Real

namespace RokickiConstant.Stammer

/-- The binary digit of the fractional part of a signed rational. -/
noncomputable def rootGridDigit (a : ℤ) (q i : ℕ) : ℕ :=
  (⌊(2:ℝ)^(i+1) * ((a:ℝ)/q)⌋ % 2).toNat

/-- A quadratic approximation on a reduced dyadic-times-odd grid forces a finite block. -/
def rootGridPrefixLaw : Prop :=
  ∀ (a : ℤ) (n q : ℕ), 1 < q → q.Coprime 2 → q.Coprime a.natAbs →
    |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2 →
    ∀ i < Nat.log 2 (2^n*q), rokickiDigit (n+i) = rootGridDigit a q i

/-- All initial digits through the matched block agree with the signed rational reading. -/
def rootGridFullPrefixLaw : Prop :=
  ∀ (a : ℤ) (n q : ℕ), 1 < q → q.Coprime 2 → q.Coprime a.natAbs →
    |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2 →
    ∀ i < n + Nat.log 2 (2^n*q), rokickiDigit i = rootGridDigit a (2^n*q) i

/-- Any doubling period of the odd denominator is a period of the rational digits. -/
def rootGridPeriodLaw : Prop := ∀ (a : ℤ) (q P : ℕ), 0 < q → 0 < P →
  2^P ≡ 1 [MOD q] → ∀ i, rootGridDigit a q (i+P) = rootGridDigit a q i

end RokickiConstant.Stammer
