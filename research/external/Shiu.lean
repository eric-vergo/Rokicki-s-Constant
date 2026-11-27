/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Util.MaynardTao.BFT.Result
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Quartic
import RokickiConstant.General.ResidueRuns

/-!
# The prime-run consequences, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh (plby/lean-proofs, `src/latest/Util/MaynardTao/BFT/Result.lean`), by
`research/external/check-shiu.sh`. It is not part of the project's v4.36.0 build.

The external theorem is used exactly as published, through `shiuHypothesis`. The imported
modules of this project are compiled from unmodified sources; they use Mathlib and Dirichlet's
theorem only.

## Main statements

* `RokickiConstant.External.rational_iff_constant_on_units`: for `q ≥ 1`, `b ≥ 2` and rational
  weights `w` on `ZMod q`, the number `∑ₙ w (rₙ) / b ^ (n + 1)` over the primes `r₀ < r₁ < ⋯`
  coprime to `q` is rational exactly when `w` is constant on the units.
* `RokickiConstant.External.linear_relations_unitClassConstant`,
  `RokickiConstant.External.linearIndependent_unitClassConstant`: the only rational linear
  relation among `1` and the unit-class constants is `∑ᵤ xᵤ = 1 / (b - 1)`.
* `RokickiConstant.External.linearIndependent_quarticPrimeSum`: `1`, `Re Z`, `Im Z` are linearly
  independent over `ℚ` for the quartic prime sum `Z` modulo `5`.
* `RokickiConstant.External.rokickiTail_extrema`: the binary error tails of `ρ` have
  `liminf = 0` and `limsup = 1`.
-/

open Filter Finset

namespace RokickiConstant.External

/-- **Shiu's theorem for every positive modulus**, from the external bounded-span theorem: for
every `a` coprime to `q` and every `L`, some `L` consecutive primes are all `≡ a (mod q)`. -/
theorem shiuHypothesis {q : ℕ} (hq : 0 < q) : ShiuHypothesis q := by
  intro a ha L
  rcases L with _ | m
  · exact ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨_, _, hrun⟩ := MaynardBFT.consecutive_primes (m + 1) (by omega)
  obtain ⟨r, _, hr, _⟩ := hrun q hq a (by simpa [Nat.Coprime] using ha) 0
  exact ⟨r, fun j hj ↦ Int.natCast_modEq_iff.mp (hr j hj)⟩

/-- **Weighted prime residues.** Let `q ≥ 1`, `b ≥ 2`, and let `w` assign a rational weight to
each residue modulo `q`. Let `r₀ < r₁ < ⋯` be the primes coprime to `q`. Then
`∑ₙ w (rₙ mod q) / b ^ (n + 1)` is rational if and only if `w` takes the same value on all
units modulo `q`. All definitions in this statement are Mathlib's. -/
theorem rational_iff_constant_on_units (q b : ℕ) (hq : 0 < q) (hb : 2 ≤ b) (w : ZMod q → ℚ) :
    (∃ r : ℚ, ∑' n : ℕ,
        (w (Nat.nth (fun p ↦ p.Prime ∧ p.Coprime q) n) : ℝ) / (b : ℝ) ^ (n + 1) = r) ↔
      ∀ u v : ZMod q, IsUnit u → IsUnit v → w u = w v := by
  have : NeZero q := ⟨hq.ne'⟩
  have h := (shiuHypothesis hq).exists_weightedResidueConstant_eq_ratCast_iff hb
    fun u ↦ w u
  refine h.trans ⟨fun hw u v hu hv ↦ ?_, fun hw u v ↦ hw u v u.isUnit v.isUnit⟩
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  exact hw u v

/-- Nonconstant rational weights on the units give an irrational weighted residue constant. -/
theorem irrational_weightedResidueConstant {q b : ℕ} [NeZero q] (hb : 2 ≤ b)
    {w : (ZMod q)ˣ → ℚ} (hw : ∃ u v, w u ≠ w v) :
    Irrational (Real.weightedResidueConstant q b w) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).irrational_weightedResidueConstant hb hw

/-- **All rational linear relations among `1` and the unit-class constants**: the rational
multiples of `∑ᵤ xᵤ = 1 / (b - 1)`. -/
theorem linear_relations_unitClassConstant {q b : ℕ} [NeZero q] (hb : 2 ≤ b) (c₀ : ℚ)
    (c : (ZMod q)ˣ → ℚ) :
    (c₀ : ℝ) + ∑ u, (c u : ℝ) * Real.unitClassConstant q b u = 0 ↔
      ∃ t : ℚ, (∀ u, c u = t) ∧ c₀ = -t / (b - 1) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).ratCast_add_sum_mul_unitClassConstant_eq_zero_iff hb c₀ c

/-- Omitting any one unit `u₀`, the number `1` and the unit-class constants `xᵤ`, `u ≠ u₀`, are
linearly independent over `ℚ`. -/
theorem linearIndependent_unitClassConstant {q b : ℕ} [NeZero q] (hb : 2 ≤ b) (u₀ : (ZMod q)ˣ) :
    LinearIndependent ℚ fun i : Option {u // u ≠ u₀} ↦
      i.elim (1 : ℝ) fun u ↦ Real.unitClassConstant q b u :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_unitClassConstant hb u₀

/-- **Quartic independence modulo `5`**: `1`, `Re Z` and `Im Z` are linearly independent over `ℚ`,
where `Z = ∑ₙ χ(rₙ) / b ^ (n + 1)` over the primes `rₙ ≠ 5` and `χ` is the quartic character
modulo `5` with `χ 2 = i`. -/
theorem linearIndependent_quarticPrimeSum {b : ℕ} (hb : 2 ≤ b) :
    LinearIndependent ℚ ![1, (quarticPrimeSum b).re, (quarticPrimeSum b).im] :=
  (shiuHypothesis (by norm_num)).linearIndependent_quarticPrimeSum hb

/-- Runs of every length of consecutive primes `≡ a (mod 4)`, for `a = 1, 3`. -/
theorem consecutivePrimesRuns_four {a : ℕ} (ha : a = 1 ∨ a = 3) : ConsecutivePrimesRuns 4 a := by
  intro L
  have hc : a.Coprime 4 := by rcases ha with rfl | rfl <;> decide
  obtain ⟨r, hr⟩ := shiuHypothesis (q := 4) (by norm_num) a hc L
  exact ⟨r, fun i hi ↦ Eq.trans (hr i hi) (Nat.mod_eq_of_lt (by omega))⟩

/-- **Exact error extrema of `ρ`**: the binary tails `∑ₖ dₙ₊ₖ / 2 ^ (k + 1)` of Rokicki's digits
have `liminf = 0` and `limsup = 1`. -/
theorem rokickiTail_extrema :
    liminf (binaryTail Real.rokickiDigit) atTop = 0 ∧
      limsup (binaryTail Real.rokickiDigit) atTop = 1 :=
  ⟨Real.liminf_binaryTail_rokickiDigit_eq_zero (consecutivePrimesRuns_four (.inl rfl)),
    Real.limsup_binaryTail_rokickiDigit_eq_one (consecutivePrimesRuns_four (.inr rfl))⟩

/-- The rationality criterion applied to an encoding of any Dirichlet character. -/
theorem character_encoding_rational_iff {q b : ℕ} [NeZero q] (hb : 2 ≤ b)
    (χ : DirichletCharacter ℂ q) (f : ℂ → ℚ) :
    (∃ r : ℚ, (∑' n : ℕ, (f (χ (coprimePrime q n)) : ℝ) / b ^ (n + 1)) = r) ↔
      ∀ u v : (ZMod q)ˣ, f (χ (u : ZMod q)) = f (χ (v : ZMod q)) :=
  (shiuHypothesis (NeZero.pos q)).exists_weightedResidueConstant_eq_ratCast_iff hb
    (fun u ↦ f (χ (u : ZMod q)))

/-- The extrema expressed directly in terms of the finite truncations of the original number. -/
theorem scaled_truncation_error_extrema :
    let E := fun n : ℕ ↦ 2 ^ n * (Real.rokickiConstant -
      ∑ k ∈ range n, (Real.rokickiDigit k : ℝ) / 2 ^ (k + 1))
    liminf E atTop = 0 ∧ limsup E atTop = 1 := by
  dsimp only
  have he (n : ℕ) : 2 ^ n * (Real.rokickiConstant -
      ∑ k ∈ range n, (Real.rokickiDigit k : ℝ) / 2 ^ (k + 1)) = binaryTail Real.rokickiDigit n := by
    rw [Real.rokickiConstant, tsum_sub_sum_eq_binaryTail_div Real.rokickiDigit_le_one]
    field_simp
  simpa only [he] using rokickiTail_extrema

end RokickiConstant.External

#check @MaynardBFT.consecutive_primes
#print axioms MaynardBFT.consecutive_primes
#print axioms RokickiConstant.External.rational_iff_constant_on_units
#print axioms RokickiConstant.External.irrational_weightedResidueConstant
#print axioms RokickiConstant.External.linear_relations_unitClassConstant
#print axioms RokickiConstant.External.linearIndependent_unitClassConstant
#print axioms RokickiConstant.External.linearIndependent_quarticPrimeSum
#print axioms RokickiConstant.External.rokickiTail_extrema

#print axioms RokickiConstant.External.character_encoding_rational_iff
#print axioms RokickiConstant.External.scaled_truncation_error_extrema
