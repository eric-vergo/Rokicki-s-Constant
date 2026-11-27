/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstant.General.Automatic
import RokickiConstant.General.GeneratingSeries
import RokickiConstantPNT.DigitDensity

/-!
# The digits of `ρ` and the coefficients of `F` are not automatic, given Shiu's theorem

The prime number theorem in arithmetic progressions gives the digits of `ρ` the mean `1 / 2`
(`RokickiConstant.PNT.tendsto_rokickiDigit_mean`). With Shiu's theorem modulo `4`, which gives
zero runs of every length, the block argument of `RokickiConstant.General.Automatic` excludes
every finite automaton, in every base `b ≥ 2` and in both reading directions. Shiu's theorem is
the only hypothesis.

## Main statements

* `RokickiConstant.PNT.not_isAutomatic_digitSeriesCoeff`: the coefficients of
  `F(z) = ∑ₖ rokickiDigit k · z ^ (k + 1)`, including the zero constant term, are not
  `b`-automatic.
* `RokickiConstant.PNT.not_isAutomatic_rokickiDigit`: the digits of `ρ`, indexed from `0`, are
  not `b`-automatic.
* The reverse-reading versions and the recursive finite-state versions of both.
-/

set_option doc.verso true
set_option doc.verso.suggestions false

namespace RokickiConstant.PNT

variable {b : ℕ}

/-- The coefficient sequence of the generating series is `rokickiCoeff`. -/
theorem digitSeriesCoeff_eq_rokickiCoeff : digitSeriesCoeff = rokickiCoeff := by
  funext n
  cases n <;> rfl

/-- **The coefficients of `F` are not automatic**: given Shiu's theorem modulo `4`, no finite
automaton reading base-`b` digits, most significant first, outputs `digitSeriesCoeff n`, for any
`b ≥ 2`. -/
theorem not_isAutomatic_digitSeriesCoeff (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ IsAutomatic b digitSeriesCoeff :=
  digitSeriesCoeff_eq_rokickiCoeff ▸ h.not_isAutomatic_rokickiCoeff tendsto_rokickiDigit_mean hb

/-- The coefficients of `F` are not automatic in reverse reading. -/
theorem not_isAutomaticReverse_digitSeriesCoeff (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ IsAutomaticReverse b digitSeriesCoeff :=
  digitSeriesCoeff_eq_rokickiCoeff ▸
    h.not_isAutomaticReverse_rokickiCoeff tendsto_rokickiDigit_mean hb

/-- The coefficients of `F` admit no recursive finite-state description. -/
theorem not_exists_state_digitSeriesCoeff (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = digitSeriesCoeff n :=
  digitSeriesCoeff_eq_rokickiCoeff ▸ h.not_exists_state_rokickiCoeff tendsto_rokickiDigit_mean hb

/-- **The digits of `ρ` are not automatic**: given Shiu's theorem modulo `4`, no finite automaton
reading base-`b` digits, most significant first, outputs `rokickiDigit n`, for any `b ≥ 2`. -/
theorem not_isAutomatic_rokickiDigit (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ IsAutomatic b Real.rokickiDigit :=
  h.not_isAutomatic_rokickiDigit tendsto_rokickiDigit_mean hb

/-- The digits of `ρ` are not automatic in reverse reading. -/
theorem not_isAutomaticReverse_rokickiDigit (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ IsAutomaticReverse b Real.rokickiDigit :=
  h.not_isAutomaticReverse_rokickiDigit tendsto_rokickiDigit_mean hb

/-- The digits of `ρ` admit no recursive finite-state description. -/
theorem not_exists_state_rokickiDigit (h : ShiuHypothesis 4) (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = Real.rokickiDigit n :=
  h.not_exists_state_rokickiDigit tendsto_rokickiDigit_mean hb

end RokickiConstant.PNT
