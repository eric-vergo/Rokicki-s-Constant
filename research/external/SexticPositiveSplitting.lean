/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.SexticExplicitSplitting
import research.external.SexticPositiveDegree
import research.external.SexticEligibility
import research.external.RadicalRootMembership

/-! # The full finite positive splitting law on sextic-eligible moduli -/

open Polynomial IntermediateField Erdos240.Kummer Towers.CField.KTheory
open Filter Erdos980.NaturalChebotarev Erdos980 RokickiConstant.IntegralSplitting
open scoped Topology
namespace RokickiConstant.SexticNonresidue

local notation "K₆" => CyclotomicField 6 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₆) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The mixed splitting polynomial has the sextic baseline degree times the product
of the exponents for the distinct odd-prime tests. -/
theorem sextic_test_degree {ι : Type} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)]
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (he : ∀ i, e i ∣ 6) :
    Module.finrank ℚ (testPolynomial ℚ p e).SplittingField = 12 * ∏ i, e i := by
  classical
  let : Algebra ℚ K₆ := CyclotomicField.algebra 6 ℚ
  let Ω := AlgebraicClosure K₆
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ K₆ Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let u : Option ι → K₆ˣ := fun j ↦ j.elim twoUnit (fun i ↦
    (primeUnit (K := K₆) (p i) (hp i))^(6 / e i))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by decide : 0 < 6)
  choose a ha using fun i : ι ↦ IsAlgClosed.exists_pow_nat_eq (p i : Ω)
    (NeZero.pos (e i))
  let B := sexticPositiveClasses p hp e he
  let r : Option ι → Ω := fun j ↦ j.elim b a
  let L := adjoin K₆ (Set.range r)
  have hpow (j : Option ι) : (r j)^6 = algebraMap K₆ Ω (u j) := by
    cases j with
    | none =>
      change b ^ 6 = algebraMap K₆ Ω 2
      rw [map_ofNat,hb]
    | some i =>
      have hd : e i ∣ 6 := he i
      have h8 : 6 = e i * (6 / e i) := (Nat.mul_div_cancel' hd).symm
      change (a i)^6 = _
      calc
        _ = ((a i)^(e i))^(6/e i) := by rw [← pow_mul,← h8]
        _ = _ := by simp [u,ha,primeUnit]
  have hgen (H : Subgroup (PowerClassGroup K₆ 6)) :
      B.carrier ≤ H ↔ ∀ j, powerClass 6 (u j) ∈ H := by
    constructor
    · intro h j
      cases j with
      | none => exact h (sexticPositiveClasses_two_mem p hp e he)
      | some i =>
        simpa [u,map_pow] using h (sexticPositiveClasses_odd_mem p hp e he i)
    · intro h
      exact sexticPositiveClasses_le p hp e he H (h none) (fun i ↦ by simpa [u,map_pow] using h (some i))
  have hL : Module.finrank K₆ L = 6 * ∏ i, e i := by
    rw [show L = kummerField K₆ Ω 6 (by decide) B from
      (DyadicNonresidue.kummerField_eq_adjoin_generators (by decide) (IsCyclotomicExtension.zeta_spec 6 ℚ K₆)
        B u r hpow hgen).symm]
    exact sextic_positive_degree Ω p hp hodd hi e he
  have hK : Module.finrank ℚ K₆ = 2 := by
    rw [IsCyclotomicExtension.finrank K₆ (cyclotomic.irreducible_rat (by decide : 0 < 6))]
    decide
  have : IsSplittingField ℚ L (testPolynomial ℚ p e) := sextic_explicit_isSplittingField p e he b hb a ha
  rw [← (IsSplittingField.algEquiv L (testPolynomial ℚ p e)).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank ℚ K₆ L,hK,hL]
  ring

/-- All finite positive tests of orders dividing six on the true
odd-prime sequence, with absolute normalization by the count of all primes. -/
theorem sexticSplitting : positiveSplitting := by
  classical
  intro n e he
  have : ∀ i : Fin n, NeZero (e i) := fun i ↦ ⟨(Nat.pos_of_dvd_of_pos (he i) (by decide)).ne'⟩
  let p : Fin n → ℕ := fun i ↦ oddPrime i
  let A := fun P : ℕ ↦ P.Prime ∧ P % 6 = 1 ∧ (∃ a : ZMod P, a^6 = 2) ∧
    ∀ i : Fin n, ¬ P ∣ p i ∧ ∃ a : ZMod P, a ^ (e i) = p i
  let f := testPolynomial ℤ p e
  let E := insert 2 (insert 3 (Set.range p))
  have hs := prime_ratio_of_reduction (testPolynomial_monic ℤ p e) A (fun P h ↦ h.1)
    E (((Set.finite_range p).insert _).insert _) (by
      intro P hp hE
      have h2 : P ≠ 2 := fun h ↦ hE (Or.inl h)
      have h3 : P ≠ 3 := fun h ↦ hE (Or.inr (Or.inl h))
      have h6 : ¬ P ∣ 6 := fun h ↦ (hp.dvd_mul.mp (show P ∣ 2*3 from h)).elim
        (fun h ↦ h2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
        (fun h ↦ h3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one))
      have hunit (i : Fin n) : ¬ P ∣ p i := by
        intro hd
        have eq := ((Nat.dvd_prime (prime_oddPrime _)).mp hd).resolve_left hp.ne_one
        exact hE (Or.inr (Or.inr ⟨i,eq.symm⟩))
      let : Fact P.Prime := ⟨hp⟩
      rw [show reduction P f = testPolynomial (ZMod P) p e from testPolynomial_map ..,
        testPolynomial_splits_iff P h6 p e he]
      simp [A,hp,hunit])
  have hodd (i : Fin n) : p i ≠ 2 := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le (i : ℕ))
    rw [oddPrime_zero] at h
    dsimp [p]
    omega
  have hd := sextic_test_degree p e (fun i ↦ prime_oddPrime _) hodd
    (oddPrime_strictMono.injective.comp Fin.val_injective) he
  have hfield : Module.finrank ℚ (FieldOf f) = 12 * ∏ i, e i := by
    unfold FieldOf rationalModel f
    rw [testPolynomial_map]
    exact hd
  rw [hfield] at hs
  have h := hs.div DyadicNonresidue.all_primes_scaled one_ne_zero
  rw [div_one] at h
  push_cast at h
  rw [one_div]
  apply h.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  have hcount : primeCount A X = RelativePrimeDensity.count Nat.Prime
      (fun P ↦ eligible P ∧ ∀ i : Fin n, ¬ P ∣ oddPrime i ∧ ∃ x : ZMod P, x^(e i) = oddPrime i) X := by
    simp [A,p,primeCount,RelativePrimeDensity.count,eligible,and_assoc]
  have hbase : ((Finset.range X).filter Nat.Prime).card =
      RelativePrimeDensity.count Nat.Prime (fun _ ↦ True) X := by
    simp [RelativePrimeDensity.count]
  change ((primeCount A X : ℝ)/erdos980Scale X) / (_/erdos980Scale X) = _
  rw [hcount, div_div_div_cancel_right₀ hX, hbase]

end RokickiConstant.SexticNonresidue
