/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.OcticExplicitSplitting
import research.external.OcticPositiveDegree
import research.external.OcticEligibility
import research.external.RadicalRootMembership

/-! # The full finite positive splitting law on octic-eligible moduli -/

open Polynomial IntermediateField Erdos240.Kummer Towers.CField.KTheory
open Filter Erdos980.NaturalChebotarev Erdos980 RokickiConstant.IntegralSplitting
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

local notation "K₈" => CyclotomicField 8 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₈) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The mixed splitting polynomial has the octic baseline degree times the product
of the exponents for the distinct odd-prime tests. -/
theorem octic_test_degree {ι : Type} [Fintype ι] (p e : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (he : ∀ i, e i ≤ 3) :
    Module.finrank ℚ (testPolynomial ℚ p e).SplittingField = 16 * ∏ i, 2 ^ e i := by
  classical
  let : Algebra ℚ K₈ := CyclotomicField.algebra 8 ℚ
  let Ω := AlgebraicClosure K₈
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ K₈ Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let u : Option ι → K₈ˣ := fun j ↦ j.elim twoUnit (fun i ↦
    (primeUnit (K := K₈) (p i) (hp i))^(8 / 2^e i))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by decide : 0 < 8)
  choose a ha using fun i : ι ↦ IsAlgClosed.exists_pow_nat_eq (p i : Ω)
    (show 0 < 2^e i by positivity)
  let B := octicPositiveClasses p hp e he
  let r : Option ι → Ω := fun j ↦ j.elim b a
  let L := adjoin K₈ (Set.range r)
  have hpow (j : Option ι) : (r j)^8 = algebraMap K₈ Ω (u j) := by
    cases j with
    | none =>
      change b ^ 8 = algebraMap K₈ Ω 2
      rw [map_ofNat,hb]
    | some i =>
      have hd : 2 ^ e i ∣ 8 := pow_dvd_pow 2 (he i)
      have h8 : 8 = 2 ^ e i * (8 / 2^e i) := (Nat.mul_div_cancel' hd).symm
      change (a i)^8 = _
      calc
        _ = ((a i)^(2^e i))^(8/2^e i) := by rw [← pow_mul,← h8]
        _ = _ := by simp [u,ha,primeUnit]
  have hgen (H : Subgroup (PowerClassGroup K₈ 8)) :
      B.carrier ≤ H ↔ ∀ j, powerClass 8 (u j) ∈ H := by
    constructor
    · intro h j
      cases j with
      | none => exact h (octicPositiveClasses_two_mem p hp e he)
      | some i =>
        simpa [u,map_pow] using h (octicPositiveClasses_odd_mem p hp e he i)
    · intro h
      exact octicPositiveClasses_le p hp e he H (h none) (fun i ↦ by simpa [u,map_pow] using h (some i))
  have hL : Module.finrank K₈ L = 4 * ∏ i, 2 ^ e i := by
    rw [show L = kummerField K₈ Ω 8 (by decide) B from
      (kummerField_eq_adjoin_generators (by decide) (IsCyclotomicExtension.zeta_spec 8 ℚ K₈)
        B u r hpow hgen).symm]
    exact octic_positive_degree Ω p hp hodd hi e he
  have hK : Module.finrank ℚ K₈ = 4 := by
    rw [IsCyclotomicExtension.finrank K₈ (cyclotomic.irreducible_rat (by decide : 0 < 8))]
    decide
  have : IsSplittingField ℚ L (testPolynomial ℚ p e) := octic_explicit_isSplittingField p e he b hb a ha
  rw [← (IsSplittingField.algEquiv L (testPolynomial ℚ p e)).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank ℚ K₈ L,hK,hL]
  ring

/-- All finite positive square, fourth-power and eighth-power tests on the true
odd-prime sequence, with absolute normalization by the count of all primes. -/
theorem octicSplitting : octicSplittingTarget := by
  classical
  intro n e he
  let p : Fin n → ℕ := fun i ↦ oddPrime i
  let A := fun P : ℕ ↦ P.Prime ∧ P % 8 = 1 ∧ (∃ a : ZMod P, a^8 = 2) ∧
    ∀ i : Fin n, ¬ P ∣ p i ∧ ∃ a : ZMod P, a ^ (2 ^ e i) = p i
  let f := testPolynomial ℤ p e
  let E := insert 2 (Set.range p)
  have hs := prime_ratio_of_reduction (testPolynomial_monic ℤ p e) A (fun P h ↦ h.1)
    E ((Set.finite_range p).insert _) (by
      intro P hp hE
      have h2 : P ≠ 2 := fun h ↦ hE (Or.inl h)
      have hunit (i : Fin n) : ¬ P ∣ p i := by
        intro hd
        have eq := ((Nat.dvd_prime (prime_oddPrime _)).mp hd).resolve_left hp.ne_one
        exact hE (Or.inr ⟨i,eq.symm⟩)
      let : Fact P.Prime := ⟨hp⟩
      rw [show reduction P f = testPolynomial (ZMod P) p e from testPolynomial_map ..,
        testPolynomial_splits_iff P h2 p e he]
      simp [A,hp,hunit])
  have hodd (i : Fin n) : p i ≠ 2 := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le (i : ℕ))
    rw [oddPrime_zero] at h
    dsimp [p]
    omega
  have hd := octic_test_degree p e (fun i ↦ prime_oddPrime _) hodd
    (oddPrime_strictMono.injective.comp Fin.val_injective) he
  have hfield : Module.finrank ℚ (FieldOf f) = 16 * ∏ i, 2 ^ e i := by
    unfold FieldOf rationalModel f
    rw [testPolynomial_map]
    exact hd
  rw [hfield] at hs
  have h := hs.div all_primes_scaled one_ne_zero
  rw [div_one] at h
  push_cast at h
  rw [show (2 : ℝ) ^ (2 * 3 - 2 : ℕ) = 16 by norm_num]
  apply h.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  have hcount : primeCount A X = testCount 3 n e X := by simp [A,primeCount,testCount,p]
  change ((primeCount A X : ℝ)/erdos980Scale X) / (_/erdos980Scale X) = _
  rw [hcount]
  field_simp

end RokickiConstant.DyadicNonresidue
