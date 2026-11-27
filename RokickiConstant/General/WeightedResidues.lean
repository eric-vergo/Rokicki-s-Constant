/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant.General.ResidueRuns
import RokickiConstant.General.SingleClass

/-!
# Weighted residues of the primes coprime to `q`, unconditionally

Let `q ≥ 1`, let `r₀ < r₁ < ⋯` be the primes coprime to `q`, let `b ≥ 2` and let `w` be rational
weights on the units modulo `q`. `RokickiConstant.General.ResidueRuns` shows, assuming Shiu's
theorem, that the **weighted residue constant**
$$`\sum_{n \geq 0} \frac{w(r_n \bmod q)}{b^{n+1}}`
is rational exactly when `w` is constant. This file proves what needs no hypothesis: each
unit-class constant `xᵤ = ∑ₙ [rₙ ≡ u] / b ^ (n + 1)` is irrational for `q ≥ 3` (its digits agree
with those of `Real.classConstant` after a shift), hence the rationality criterion holds for the
moduli with two unit classes, `q = 3, 4, 6`. For `q = 4` the primes coprime to `q` are the odd
primes, and the unit-class constant of `3` in base `2` is Rokicki's constant.

## Main statements

* `Real.irrational_unitClassConstant`, `Real.exists_weightedResidueConstant_four_eq_ratCast_iff`,
  `Real.unitClassConstant_four_three_two`: unconditional results and the bridge to `ρ`.

## Tags

irrational, consecutive primes, residue classes
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace Real

open RokickiConstant

variable {q : ℕ} [NeZero q] {b : ℕ}

/-- **Unit-class constants are irrational**, unconditionally: for `q ≥ 3`, every unit `u` modulo
`q` and every base `b ≥ 2`. The digits agree with those of `classConstant q u b` after a shift
(`exists_forall_coprimePrime_add_eq`), and that constant is irrational. -/
theorem irrational_unitClassConstant (hq : 3 ≤ q) (hb : 2 ≤ b) (u : (ZMod q)ˣ) :
    Irrational (unitClassConstant q b u) := by
  set a := (u : ZMod q).val
  have ha : a.Coprime q := ZMod.val_coe_unit_coprime u
  obtain ⟨j, hj⟩ := exists_forall_coprimePrime_add_eq (NeZero.ne q)
  have h := irrational_classConstant hq ha hb
  set d : ℕ → ℚ := fun k ↦ if Nat.nth Nat.Prime k % q = a % q then 1 else 0
  set d' : ℕ → ℚ := fun n ↦ if coprimePrimeUnit q n = u then 1 else 0
  have hd (k : ℕ) : |(d k : ℝ)| ≤ 1 := by simp only [d]; split_ifs <;> simp
  have hd' (n : ℕ) : |(d' n : ℝ)| ≤ 1 := by simp only [d']; split_ifs <;> simp
  have hc : classConstant q a b = ∑' k : ℕ, (d k : ℝ) / b ^ (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    simp only [d]
    split_ifs <;> simp
  rw [hc] at h
  refine h.tsum_div_pow_of_shift_eq hb hd hd' (j := q) (K := j) fun i ↦ ?_
  simp only [d]
  congr 1
  rw [Units.ext_iff, coe_coprimePrimeUnit, hj i, eq_iff_iff, ← ZMod.natCast_zmod_val (u : ZMod q),
    ZMod.natCast_eq_natCast_iff']

/-- **Moduli with two unit classes, unconditionally.** If `q ≥ 3` has exactly the units `1` and
`u` (that is, `q ∈ {3, 4, 6}`), a weighted residue constant with rational weights is rational if
and only if the two weights agree. -/
theorem exists_weightedResidueConstant_eq_ratCast_iff_of_two_units (hq : 3 ≤ q) (hb : 2 ≤ b)
    {u : (ZMod q)ˣ} (hu₁ : u ≠ 1) (hu : ∀ v : (ZMod q)ˣ, v = 1 ∨ v = u) (w : (ZMod q)ˣ → ℚ) :
    (∃ r : ℚ, weightedResidueConstant q b w = r) ↔ ∀ v v', w v = w v' := by
  have hsplit : weightedResidueConstant q b w =
      ((w 1 / (b - 1) : ℚ) : ℝ) + ((w u - w 1 : ℚ) : ℝ) * unitClassConstant q b u := by
    have hs := sum_unitClassConstant (q := q) hb
    rw [weightedResidueConstant_eq_sum hb]
    have huniv : (univ : Finset (ZMod q)ˣ) = {1, u} := by
      ext v
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hu v
    rw [huniv, sum_pair hu₁.symm] at hs ⊢
    have hb1 : (b : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    push_cast
    rw [div_eq_mul_one_div, ← hs]
    ring
  constructor
  · rintro ⟨r, hr⟩ v v'
    by_contra hne
    have hne' : w u - w 1 ≠ 0 := by
      intro h0
      rcases hu v with rfl | rfl <;> rcases hu v' with rfl | rfl <;>
        simp_all [sub_eq_zero]
    refine irrational_unitClassConstant hq hb u ⟨(r - w 1 / (b - 1)) / (w u - w 1), ?_⟩
    have hne'' : ((w u - w 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne'
    rw [hr] at hsplit
    push_cast at hsplit hne'' ⊢
    field_simp
    linarith
  · intro h
    have : w = fun _ ↦ w 1 := funext fun v ↦ h v 1
    rw [this, weightedResidueConstant_const hb]
    exact ⟨_, rfl⟩

/-- The unit `3` modulo `4`. -/
def unitThreeModFour : (ZMod 4)ˣ := ZMod.unitOfCoprime 3 (by norm_num)

/-- **Index bridge for Rokicki's digits**: the unit-class constant of `3` modulo `4` in base `b`
is Rokicki's digit sequence read in base `b`. -/
theorem unitClassConstant_four_three (b : ℕ) :
    unitClassConstant 4 b unitThreeModFour = rokickiConstantBase b := by
  refine tsum_congr fun n ↦ ?_
  have hd : rokickiDigit n = if oddPrime n % 4 = 3 then 1 else 0 := rfl
  have hiff : coprimePrimeUnit 4 n = unitThreeModFour ↔ oddPrime n % 4 = 3 := by
    rw [Units.ext_iff, coe_coprimePrimeUnit, coprimePrime_four, unitThreeModFour,
      ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff']
  rw [hd]
  by_cases h : oddPrime n % 4 = 3
  · simp [h, hiff.2 h]
  · simp [h, mt hiff.1 h]

/-- **Rokicki's constant is a unit-class constant**: `ρ = ∑ₙ [rₙ ≡ 3 (mod 4)] / 2 ^ (n + 1)`
over the primes `rₙ` coprime to `4`. -/
theorem unitClassConstant_four_three_two :
    unitClassConstant 4 2 unitThreeModFour = rokickiConstant := by
  rw [unitClassConstant_four_three, rokickiConstantBase_two]

/-- The units modulo `4` are `1` and `3`. -/
theorem eq_one_or_eq_unitThreeModFour (v : (ZMod 4)ˣ) : v = 1 ∨ v = unitThreeModFour := by
  have hc := ZMod.val_coe_unit_coprime v
  have hl := ZMod.val_lt (v : ZMod 4)
  have h : (v : ZMod 4).val = 1 ∨ (v : ZMod 4).val = 3 := by
    interval_cases h : (v : ZMod 4).val <;> revert hc <;> decide
  rcases h with h | h
  · left
    rw [Units.ext_iff, ← ZMod.natCast_zmod_val (v : ZMod 4), h]
    rfl
  · right
    rw [Units.ext_iff, ← ZMod.natCast_zmod_val (v : ZMod 4), h]
    rfl

/-- **Weighted residues modulo `4`, unconditionally**: for rational weights `w₁, w₃` on the
odd primes `≡ 1` and `≡ 3 (mod 4)` and any base `b ≥ 2`, the number
`∑ₙ w (pₙ₊₂ mod 4) / b ^ (n + 1)` is rational if and only if `w₁ = w₃`. -/
theorem exists_weightedResidueConstant_four_eq_ratCast_iff (hb : 2 ≤ b) (w : (ZMod 4)ˣ → ℚ) :
    (∃ r : ℚ, weightedResidueConstant 4 b w = r) ↔ ∀ v v', w v = w v' :=
  exists_weightedResidueConstant_eq_ratCast_iff_of_two_units (by norm_num) hb
    (u := unitThreeModFour) (by decide) eq_one_or_eq_unitThreeModFour w

end Real
