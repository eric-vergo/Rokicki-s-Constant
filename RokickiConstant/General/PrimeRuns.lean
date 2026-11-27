/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.WeightedResidues
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.PrimeWords

/-! # Interfaces for the external consecutive-prime theorem -/

open Filter

namespace RokickiConstant

/-- The external formulation of bounded-span runs for all positive lengths and moduli.
Corollary 3 of Banks, Freiberg and Turnage-Butterbaugh states the bound for length at least
two and modulus at least three. Its constant depends only on the length. -/
def BoundedSpanPrimeRuns : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℕ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ,
    Int.gcd a (q : ℤ) = 1 → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
      (∀ j < m, (Nat.nth Nat.Prime (r + j) : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
      Nat.nth Nat.Prime (r + m - 1) - Nat.nth Nat.Prime r ≤ q * C

/-- The bounded-span statement supplies the exact natural-number run hypothesis used by the
classification, including length zero and the prime at index zero. -/
theorem BoundedSpanPrimeRuns.shiuHypothesis (h : BoundedSpanPrimeRuns) {q : ℕ} (hq : 0 < q) :
    ShiuHypothesis q := by
  intro a ha L
  rcases L with _ | m
  · exact ⟨0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  obtain ⟨_, _, hrun⟩ := h (m + 1) (by omega)
  obtain ⟨r, _, hr, _⟩ := hrun q hq a (by simpa [Nat.Coprime] using ha) 0
  exact ⟨r, fun j hj ↦ Int.natCast_modEq_iff.mp (hr j hj)⟩

/-- Conversion to a modulus and its chosen representative for the error extrema. -/
theorem ShiuHypothesis.consecutivePrimesRuns {q a : ℕ} (h : ShiuHypothesis q)
    (ha : a.Coprime q) (hlt : a < q) : ConsecutivePrimesRuns q a := by
  intro L
  obtain ⟨r, hr⟩ := h a ha L
  exact ⟨r, fun i hi ↦ Eq.trans (hr i hi) (Nat.mod_eq_of_lt hlt)⟩

/-- The same prime theorem used by the weight classification gives both error extrema. -/
theorem ShiuHypothesis.rokickiTail_extrema (h : ShiuHypothesis 4) :
    liminf (binaryTail Real.rokickiDigit) atTop = 0 ∧
      limsup (binaryTail Real.rokickiDigit) atTop = 1 :=
  ⟨Real.liminf_binaryTail_rokickiDigit_eq_zero (h.consecutivePrimesRuns (by decide) (by decide)),
    Real.limsup_binaryTail_rokickiDigit_eq_one (h.consecutivePrimesRuns (by decide) (by decide))⟩

/-- Any rational encoding of a character of arbitrary order gives a rational constant exactly
when it is constant on the character values attained on the units modulo the modulus. -/
theorem ShiuHypothesis.character_encoding_rational_iff {q b : ℕ} [NeZero q]
    (h : ShiuHypothesis q) (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q) (f : ℂ → ℚ) :
    (∃ r : ℚ, (∑' n : ℕ, (f (χ (coprimePrime q n)) : ℝ) / b ^ (n + 1)) = r) ↔
      ∀ u v : (ZMod q)ˣ, f (χ (u : ZMod q)) = f (χ (v : ZMod q)) :=
  h.exists_weightedResidueConstant_eq_ratCast_iff hb (fun u ↦ f (χ (u : ZMod q)))

/-- Both ends of monochromatic runs, for each binary digit and every prescribed length.
The quantifier on the starting index is infinitude, without a frequency claim. -/
theorem ShiuHypothesis.rokicki_run_boundaries (h : ShiuHypothesis 4) {c : ℕ} (hc : c ≤ 1)
    (L : ℕ) :
    (∃ᶠ n in atTop, (∀ i < L, Real.rokickiDigit (n + i) = c) ∧ Real.rokickiDigit (n + L) ≠ c) ∧
      (∃ᶠ n in atTop, Real.rokickiDigit n ≠ c ∧ ∀ i < L, Real.rokickiDigit (n + 1 + i) = c) := by
  have ha : ∀ k, ∃ n, ∀ i < k, Real.rokickiDigit (n + i) = c := by
    interval_cases c
    · exact (h.consecutivePrimesRuns (by decide : Nat.Coprime 1 4) (by decide)
        ).exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_zero_iff
    · exact (h.consecutivePrimesRuns (by decide : Nat.Coprime 3 4) (by decide)
        ).exists_forall_lt_rokickiDigit_eq fun _ ↦ Real.rokickiDigit_eq_one_iff
  have hrun := frequently_forall_lt_of_forall_exists (P := fun k ↦ Real.rokickiDigit k = c) ha L
  have hother : ∃ᶠ n in atTop, Real.rokickiDigit n ≠ c := by
    interval_cases c
    · exact frequently_atTop.mpr Real.rokickiDigit_frequently_ne_zero
    · exact frequently_atTop.mpr Real.rokickiDigit_frequently_ne_one
  exact ⟨frequently_run_before_change hrun hother, frequently_change_before_run hrun hother⟩

end RokickiConstant
