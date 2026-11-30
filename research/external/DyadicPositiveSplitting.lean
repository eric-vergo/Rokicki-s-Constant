/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicExplicitSplitting
import research.external.DyadicPositiveDegree
import research.external.OcticEligibility
import research.external.RadicalRootMembership

/-! # The full finite positive splitting law on dyadic-eligible moduli -/

open Polynomial IntermediateField Erdos240.Kummer Towers.CField.KTheory
open Filter Erdos980.NaturalChebotarev Erdos980 RokickiConstant.IntegralSplitting
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

variable (k : ℕ)
local notation "radix" => (2^k : ℕ)
local notation "Kdy" => CyclotomicField radix ℚ
local notation "twoUnit" => Units.mk0 (2 : Kdy) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The mixed splitting polynomial has the dyadic baseline degree times the product
of the exponents for the distinct odd-prime tests. -/
theorem dyadic_test_degree (hk : 3 ≤ k) {ι : Type} [Fintype ι] (p e : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (he : ∀ i, e i ≤ k) :
    Module.finrank ℚ (dyadicTestPolynomial k ℚ p e).SplittingField = 2^(2*k-2) * ∏ i, 2 ^ e i := by
  classical
  let : Algebra ℚ Kdy := CyclotomicField.algebra radix ℚ
  let Ω := AlgebraicClosure Kdy
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ Kdy Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let u : Option ι → Kdyˣ := fun j ↦ j.elim twoUnit (fun i ↦
    (primeUnit (K := Kdy) (p i) (hp i))^(radix / 2^e i))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by positivity : 0 < radix)
  choose a ha using fun i : ι ↦ IsAlgClosed.exists_pow_nat_eq (p i : Ω)
    (show 0 < 2^e i by positivity)
  let B := dyadicPositiveClasses k hk p hp e he
  let r : Option ι → Ω := fun j ↦ j.elim b a
  let L := adjoin Kdy (Set.range r)
  have hpow (j : Option ι) : (r j)^radix = algebraMap Kdy Ω (u j) := by
    cases j with
    | none =>
      change b ^ radix = algebraMap Kdy Ω 2
      rw [map_ofNat,hb]
    | some i =>
      have hd : 2 ^ e i ∣ radix := pow_dvd_pow 2 (he i)
      have h8 : radix = 2 ^ e i * (radix / 2^e i) := (Nat.mul_div_cancel' hd).symm
      change (a i)^radix = _
      calc
        _ = ((a i)^(2^e i))^(radix/2^e i) := by rw [← pow_mul,← h8]
        _ = _ := by simp [u,ha,primeUnit]
  have hgen (H : Subgroup (PowerClassGroup Kdy radix)) :
      B.carrier ≤ H ↔ ∀ j, powerClass radix (u j) ∈ H := by
    constructor
    · intro h j
      cases j with
      | none => exact h (dyadicPositiveClasses_two_mem k hk p hp e he)
      | some i =>
        simpa [u,map_pow] using h (dyadicPositiveClasses_odd_mem k hk p hp e he i)
    · intro h
      exact dyadicPositiveClasses_le k hk p hp e he H (h none) (fun i ↦ by simpa [u,map_pow] using h (some i))
  have hL : Module.finrank Kdy L = 2^(k-1) * ∏ i, 2 ^ e i := by
    rw [show L = kummerField Kdy Ω radix (by positivity) B from
      (kummerField_eq_adjoin_generators (by positivity) (IsCyclotomicExtension.zeta_spec radix ℚ Kdy)
        B u r hpow hgen).symm]
    exact dyadic_positive_degree k hk Ω p hp hodd hi e he
  have hK : Module.finrank ℚ Kdy = 2^(k-1) := by
    rw [IsCyclotomicExtension.finrank Kdy (cyclotomic.irreducible_rat (by positivity : 0 < radix))]
    simp [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
  have : IsSplittingField ℚ L (dyadicTestPolynomial k ℚ p e) := dyadic_explicit_isSplittingField k p e he b hb a ha
  rw [← (IsSplittingField.algEquiv L (dyadicTestPolynomial k ℚ p e)).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank ℚ Kdy L,hK,hL]
  rw [← mul_assoc, ← pow_add, show k-1+(k-1) = 2*k-2 by omega]

/-- All finite positive dyadic power tests up to the given radix on the true
odd-prime sequence, with absolute normalization by the count of all primes. -/
theorem dyadicSplitting (hk : 3 ≤ k) : positiveSplittingTarget k := by
  classical
  intro n e he
  let p : Fin n → ℕ := fun i ↦ oddPrime i
  let A := fun P : ℕ ↦ P.Prime ∧ P % radix = 1 ∧ (∃ a : ZMod P, a^radix = 2) ∧
    ∀ i : Fin n, ¬ P ∣ p i ∧ ∃ a : ZMod P, a ^ (2 ^ e i) = p i
  let f := dyadicTestPolynomial k ℤ p e
  let E := insert 2 (Set.range p)
  have hs := prime_ratio_of_reduction (dyadicTestPolynomial_monic k ℤ p e) A (fun P h ↦ h.1)
    E ((Set.finite_range p).insert _) (by
      intro P hp hE
      have h2 : P ≠ 2 := fun h ↦ hE (Or.inl h)
      have hunit (i : Fin n) : ¬ P ∣ p i := by
        intro hd
        have eq := ((Nat.dvd_prime (prime_oddPrime _)).mp hd).resolve_left hp.ne_one
        exact hE (Or.inr ⟨i,eq.symm⟩)
      let : Fact P.Prime := ⟨hp⟩
      rw [show reduction P f = dyadicTestPolynomial k (ZMod P) p e from dyadicTestPolynomial_map ..,
        dyadicTestPolynomial_splits_iff k (by omega) P h2 p e he]
      simp [A,hp,hunit])
  have hodd (i : Fin n) : p i ≠ 2 := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le (i : ℕ))
    rw [oddPrime_zero] at h
    dsimp [p]
    omega
  have hd := dyadic_test_degree k hk p e (fun i ↦ prime_oddPrime _) hodd
    (oddPrime_strictMono.injective.comp Fin.val_injective) he
  have hfield : Module.finrank ℚ (FieldOf f) = 2^(2*k-2) * ∏ i, 2 ^ e i := by
    unfold FieldOf rationalModel f
    rw [dyadicTestPolynomial_map]
    exact hd
  rw [hfield] at hs
  have h := hs.div all_primes_scaled one_ne_zero
  rw [div_one] at h
  push_cast at h
  apply h.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  have hcount : primeCount A X = testCount k n e X := by simp [A,primeCount,testCount,p]
  change ((primeCount A X : ℝ)/erdos980Scale X) / (_/erdos980Scale X) = _
  rw [hcount]
  field_simp

end RokickiConstant.DyadicNonresidue
