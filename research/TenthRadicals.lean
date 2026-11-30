/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicOddRadicals
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Rational prime classes in the tenth cyclotomic field -/

open Finset
namespace RokickiConstant.TenthNonresidue

local notation "K" => CyclotomicField 10 ℚ

set_option backward.isDefEq.respectTransparency false in
/-- In the tenth cyclotomic field every rational prime other than five is unramified. -/
theorem not_dvd_discr_tenth {q : ℕ} (hq : q.Prime) (h5 : q ≠ 5) :
    ¬ (q : ℤ) ∣ NumberField.discr K := by
  let : Algebra ℚ K := CyclotomicField.algebra 10 ℚ
  have hd : NumberField.discr K = 125 := by
    rw [IsCyclotomicExtension.Rat.discr 10 K]
    have hf : Nat.primeFactors 10 = {2, 5} := by
      rw [show 10 = 2 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide)]
      rw [Nat.prime_two.primeFactors, (by decide : Nat.Prime 5).primeFactors]
      rfl
    rw [hf, show Nat.totient 10 = 4 by decide]
    norm_num
  rw [hd]
  intro h
  have hn : q ∣ (5 : ℕ) ^ 3 := by exact_mod_cast h
  exact h5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hn)).resolve_left hq.ne_one)

/-- Unramified coordinates have full order, including the eligibility coordinate two. -/
theorem ten_dvd_exponent {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (e : ι → ℕ)
    {z : K} (hz : z ^ 10 = ∏ i, (p i : K) ^ e i) (i : ι) (h5 : p i ≠ 5) :
    10 ∣ e i :=
  DyadicNonresidue.dvd_exponent_of_unramified_prime p hp hi e 10 hz i
    (not_dvd_discr_tenth (hp i) h5)

set_option backward.isDefEq.respectTransparency false in
/-- The rational norm forces divisibility by five even at the ramified prime. -/
theorem five_dvd_exponent {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (e : ι → ℕ)
    {z : K} (hz : z ^ 10 = ∏ i, (p i : K) ^ e i) (i : ι) : 5 ∣ e i := by
  classical
  let : Algebra ℚ K := CyclotomicField.algebra 10 ℚ
  let N := ∏ j, p j ^ e j
  have hN : 0 < N := prod_pos fun j _ ↦ pow_pos (hp j).pos _
  have he : z ^ 10 = algebraMap ℚ K (N : ℚ) := by simpa [N] using hz
  have hn := congrArg (Algebra.norm ℚ) he
  rw [map_pow, Algebra.norm_algebraMap] at hn
  have hd : Module.finrank ℚ K = 4 :=
    (IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat
      (by decide : 0 < 10))).trans (by decide)
  rw [hd] at hn
  have hfac : N.factorization (p i) = e i := by
    rw [Nat.factorization_prod_apply (fun j _ ↦ pow_ne_zero _ (hp j).ne_zero)]
    rw [sum_eq_single i]
    · simp [Nat.factorization_pow, (hp i).factorization]
    · intro j _ hji
      simp [Nat.factorization_pow, (hp j).factorization, hi.ne hji]
    · simp
  have : Fact (p i).Prime := ⟨hp i⟩
  have hh := congrArg (padicValRat (p i)) hn
  rw [padicValRat.pow, padicValRat.pow, padicValRat.of_nat] at hh
  first | rw [Nat.multiplicity_eq_factorization (hp i)] at hh
        | rw [padicValNat_def hN.ne', Nat.multiplicity_eq_factorization (hp i) hN.ne'] at hh
  change (10 : ℤ) * padicValRat (p i) _ = 4 * (N.factorization (p i) : ℤ) at hh
  rw [hfac] at hh
  omega

end RokickiConstant.TenthNonresidue
