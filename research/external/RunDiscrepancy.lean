/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.external.Shiu
import RokickiConstant.General.RunDiscrepancy

/-!
# Unbounded character sums in every order, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh (plby/lean-proofs, `src/latest/Util/MaynardTao/BFT/Result.lean`), through
`RokickiConstant.External.shiuHypothesis` of `research/external/Shiu.lean`. It is not part of the
project's v4.36.0 build.

Here `p_0 = 2 < p_1 < ⋯` are all the primes (`Nat.nth Nat.Prime`), and `S_χ(n) = ∑_{k<n} χ(p_k)`.

## Main statements

* `RokickiConstant.External.not_exists_norm_sum_sub_add_mul_le`: for every nonprincipal Dirichlet
  character `χ`, of any order, `S_χ(n)` is not `a + c n + O(1)` for any complex `a` and `c`.
* `RokickiConstant.External.not_exists_norm_sum_le`: `S_χ` is unbounded.
* `RokickiConstant.External.not_exists_abs_sum_re_mul_sub_le`,
  `RokickiConstant.External.not_exists_abs_sum_re_sub_le`,
  `RokickiConstant.External.not_exists_abs_sum_im_sub_le`: the same for every real projection
  `re (u · S_χ)` that is not constant on the units; this includes `re S_χ` always and `im S_χ`
  when `χ ^ 2 ≠ 1`.
* `RokickiConstant.External.not_exists_norm_sum_nth_prime_sub_le`,
  `RokickiConstant.External.not_exists_norm_sum_coprimePrimeUnit_sub_le`: arbitrary weights
  in a real normed space, nonconstant on the units, over all primes or over the primes coprime
  to `q`.
-/

open Finset

namespace RokickiConstant.External

variable {q : ℕ} [NeZero q]

/-- Weights on `ZMod q` that are not constant on the units, summed over all primes, are at
unbounded distance from every affine trend. -/
theorem not_exists_norm_sum_nth_prime_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ZMod q → E} (hf : ∃ u v : (ZMod q)ˣ, f u ≠ f v) :
    ¬ ∃ a c : E, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, f (Nat.nth Nat.Prime k) - (a + (n : ℝ) • c)‖ ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_norm_sum_nth_prime_sub_le hf

/-- Nonconstant weights on the units, summed over the primes coprime to `q`, are at unbounded
distance from every affine trend. -/
theorem not_exists_norm_sum_coprimePrimeUnit_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : (ZMod q)ˣ → E} (hw : ∃ u v, w u ≠ w v) :
    ¬ ∃ a c : E, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, w (coprimePrimeUnit q k) - (a + (n : ℝ) • c)‖ ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_norm_sum_coprimePrimeUnit_sub_le hw

variable {χ : DirichletCharacter ℂ q}

/-- **Every nonprincipal character, every slope.** `S_χ(n) = ∑_{k<n} χ(p_k)` is not
`a + c n + O(1)` for any complex `a` and `c`. -/
theorem not_exists_norm_sum_sub_add_mul_le (hχ : χ ≠ 1) :
    ¬ ∃ a c : ℂ, ∃ C : ℝ,
      ∀ n, ‖∑ k ∈ range n, χ (Nat.nth Nat.Prime k) - (a + c * n)‖ ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_norm_sum_sub_add_mul_le hχ

/-- **Unbounded character sums in every order.** -/
theorem not_exists_norm_sum_le (hχ : χ ≠ 1) :
    ¬ ∃ C : ℝ, ∀ n, ‖∑ k ∈ range n, χ (Nat.nth Nat.Prime k)‖ ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_norm_sum_le hχ

/-- Every real projection `re (u · χ)` that is not constant on the units. -/
theorem not_exists_abs_sum_re_mul_sub_le {u : ℂ}
    (hu : ∃ s t : (ZMod q)ˣ, (u * χ s).re ≠ (u * χ t).re) :
    ¬ ∃ a c C : ℝ,
      ∀ n, |∑ k ∈ range n, (u * χ (Nat.nth Nat.Prime k)).re - (a + c * n)| ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_abs_sum_re_mul_sub_le hu

/-- `re S_χ` for a nonprincipal `χ`. -/
theorem not_exists_abs_sum_re_sub_le (hχ : χ ≠ 1) :
    ¬ ∃ a c C : ℝ, ∀ n, |∑ k ∈ range n, (χ (Nat.nth Nat.Prime k)).re - (a + c * n)| ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_abs_sum_re_sub_le hχ

/-- `im S_χ` for a nonreal `χ`. -/
theorem not_exists_abs_sum_im_sub_le (hχ : χ ^ 2 ≠ 1) :
    ¬ ∃ a c C : ℝ, ∀ n, |∑ k ∈ range n, (χ (Nat.nth Nat.Prime k)).im - (a + c * n)| ≤ C :=
  (shiuHypothesis (NeZero.pos q)).not_exists_abs_sum_im_sub_le hχ

end RokickiConstant.External

#print axioms RokickiConstant.External.not_exists_norm_sum_nth_prime_sub_le
#print axioms RokickiConstant.External.not_exists_norm_sum_coprimePrimeUnit_sub_le
#print axioms RokickiConstant.External.not_exists_norm_sum_sub_add_mul_le
#print axioms RokickiConstant.External.not_exists_norm_sum_le
#print axioms RokickiConstant.External.not_exists_abs_sum_re_mul_sub_le
#print axioms RokickiConstant.External.not_exists_abs_sum_re_sub_le
#print axioms RokickiConstant.External.not_exists_abs_sum_im_sub_le
