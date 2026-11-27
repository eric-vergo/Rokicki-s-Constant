/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.external.PrimeDigitInputs
import RokickiConstant.General.Automatic

/-!
# The digits of `ρ` and the coefficients of `F` are not automatic, unconditionally

The Lean 4.33 check combines the bounded-span theorem with this project’s digit-density
proof from the prime number theorem in arithmetic progressions. Both inputs refer to the
same odd-prime indexing. Run `bash research/external/check-shiu.sh`.

## Main statements

For every base `b ≥ 2`:

* `RokickiConstant.External.not_isAutomatic_rokickiCoeff`: no finite automaton reading the
  base-`b` digits of `n`, most significant first, outputs the coefficient `rokickiCoeff n` of
  `zⁿ` in `F(z) = ∑ₖ rokickiDigit k · z ^ (k + 1)` (with `rokickiCoeff 0 = 0`).
* `RokickiConstant.External.not_isAutomatic_rokickiDigit`: the same for the digits of `ρ`,
  indexed from `0`.
* The reverse-reading versions and the recursive finite-state versions of both.
-/

open Filter Finset Topology

namespace RokickiConstant.External

variable {b : ℕ}

/-- **The coefficients of `F` are not automatic**: no finite automaton reading base-`b` digits,
most significant first, outputs `rokickiCoeff n`, for any `b ≥ 2`. -/
theorem not_isAutomatic_rokickiCoeff (hb : 2 ≤ b) : ¬ IsAutomatic b rokickiCoeff :=
  (shiuHypothesis (by norm_num)).not_isAutomatic_rokickiCoeff PNT.tendsto_rokickiDigit_mean hb

/-- The coefficients of `F` are not automatic in reverse reading. -/
theorem not_isAutomaticReverse_rokickiCoeff (hb : 2 ≤ b) : ¬ IsAutomaticReverse b rokickiCoeff :=
  (shiuHypothesis (by norm_num)).not_isAutomaticReverse_rokickiCoeff
    PNT.tendsto_rokickiDigit_mean hb

/-- The coefficients of `F` admit no recursive finite-state description
`s (b * n + i) = t (s n) i`, `τ (s n) = rokickiCoeff n` for `n > 0` and `i < b`. -/
theorem not_exists_state_rokickiCoeff (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = rokickiCoeff n :=
  (shiuHypothesis (by norm_num)).not_exists_state_rokickiCoeff PNT.tendsto_rokickiDigit_mean hb

/-- **The digits of `ρ` are not automatic**: no finite automaton reading base-`b` digits, most
significant first, outputs `rokickiDigit n`, for any `b ≥ 2`. -/
theorem not_isAutomatic_rokickiDigit (hb : 2 ≤ b) : ¬ IsAutomatic b Real.rokickiDigit :=
  (shiuHypothesis (by norm_num)).not_isAutomatic_rokickiDigit PNT.tendsto_rokickiDigit_mean hb

/-- The digits of `ρ` are not automatic in reverse reading. -/
theorem not_isAutomaticReverse_rokickiDigit (hb : 2 ≤ b) :
    ¬ IsAutomaticReverse b Real.rokickiDigit :=
  (shiuHypothesis (by norm_num)).not_isAutomaticReverse_rokickiDigit
    PNT.tendsto_rokickiDigit_mean hb

/-- The digits of `ρ` admit no recursive finite-state description. -/
theorem not_exists_state_rokickiDigit (hb : 2 ≤ b) :
    ¬ ∃ (σ : Type) (_ : Finite σ) (s : ℕ → σ) (t : σ → ℕ → σ) (τ : σ → ℕ),
      (∀ n, 0 < n → ∀ i < b, s (b * n + i) = t (s n) i) ∧
        ∀ n, 0 < n → τ (s n) = Real.rokickiDigit n :=
  (shiuHypothesis (by norm_num)).not_exists_state_rokickiDigit PNT.tendsto_rokickiDigit_mean hb

end RokickiConstant.External

#print axioms RokickiConstant.External.not_isAutomatic_rokickiCoeff
#print axioms RokickiConstant.External.not_isAutomaticReverse_rokickiCoeff
#print axioms RokickiConstant.External.not_exists_state_rokickiCoeff
#print axioms RokickiConstant.External.not_isAutomatic_rokickiDigit
#print axioms RokickiConstant.External.not_isAutomaticReverse_rokickiDigit
#print axioms RokickiConstant.External.not_exists_state_rokickiDigit
