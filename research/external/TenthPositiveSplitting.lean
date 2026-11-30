/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthExplicitSplitting
import research.external.TenthPositiveDegree
import research.external.OcticEligibility
import research.external.QuarticPolynomialDensity
import research.external.TenthEffectiveTests
import research.external.RadicalRootMembership

/-! # The full finite positive splitting law on tenth-eligible moduli -/

open Polynomial IntermediateField Erdos240.Kummer Towers.CField.KTheory
open Filter Erdos980.NaturalChebotarev Erdos980 RokickiConstant.IntegralSplitting
open scoped Topology
namespace RokickiConstant.TenthNonresidue

local notation "K₁₀" => CyclotomicField 10 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₁₀) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The mixed splitting polynomial has the tenth baseline degree times the product
of the exponents for the distinct odd-prime tests. -/
theorem tenth_test_degree {ι : Type} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)]
    (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    (he : ∀ i, e i ∣ 10) (hf : ∀ i, p i = 5 → e i ∣ 5) :
    Module.finrank ℚ (testPolynomial ℚ p e).SplittingField = 40 * ∏ i, e i := by
  classical
  let : Algebra ℚ K₁₀ := CyclotomicField.algebra 10 ℚ
  let Ω := AlgebraicClosure K₁₀
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ K₁₀ Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let u : Option ι → K₁₀ˣ := fun j ↦ j.elim twoUnit (fun i ↦
    (primeUnit (K := K₁₀) (p i) (hp i))^(10 / e i))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by decide : 0 < 10)
  choose a ha using fun i : ι ↦ IsAlgClosed.exists_pow_nat_eq (p i : Ω)
    (NeZero.pos (e i))
  let B := tenthPositiveClasses p hp e he
  let r : Option ι → Ω := fun j ↦ j.elim b a
  let L := adjoin K₁₀ (Set.range r)
  have hpow (j : Option ι) : (r j)^10 = algebraMap K₁₀ Ω (u j) := by
    cases j with
    | none =>
      change b ^ 10 = algebraMap K₁₀ Ω 2
      rw [map_ofNat,hb]
    | some i =>
      have hd : e i ∣ 10 := he i
      have h8 : 10 = e i * (10 / e i) := (Nat.mul_div_cancel' hd).symm
      change (a i)^10 = _
      calc
        _ = ((a i)^(e i))^(10/e i) := by rw [← pow_mul,← h8]
        _ = _ := by simp [u,ha,primeUnit]
  have hgen (H : Subgroup (PowerClassGroup K₁₀ 10)) :
      B.carrier ≤ H ↔ ∀ j, powerClass 10 (u j) ∈ H := by
    constructor
    · intro h j
      cases j with
      | none => exact h (tenthPositiveClasses_two_mem p hp e he)
      | some i =>
        simpa [u,map_pow] using h (tenthPositiveClasses_odd_mem p hp e he i)
    · intro h
      exact tenthPositiveClasses_le p hp e he H (h none) (fun i ↦ by simpa [u,map_pow] using h (some i))
  have hL : Module.finrank K₁₀ L = 10 * ∏ i, e i := by
    rw [show L = kummerField K₁₀ Ω 10 (by decide) B from
      (DyadicNonresidue.kummerField_eq_adjoin_generators (by decide) (IsCyclotomicExtension.zeta_spec 10 ℚ K₁₀)
        B u r hpow hgen).symm]
    exact tenth_positive_degree Ω p hp hodd hi e he hf
  have hK : Module.finrank ℚ K₁₀ = 4 := by
    rw [IsCyclotomicExtension.finrank K₁₀ (cyclotomic.irreducible_rat (by decide : 0 < 10))]
    decide
  have : IsSplittingField ℚ L (testPolynomial ℚ p e) := tenth_explicit_isSplittingField p e he b hb a ha
  rw [← (IsSplittingField.algEquiv L (testPolynomial ℚ p e)).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank ℚ K₁₀ L,hK,hL]
  ring

/-- All finite positive tests of orders dividing ten on the true
odd-prime sequence, with absolute normalization by the count of all primes. -/
private theorem reduced_splitting {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, e i ∣ 10)
    (hf : ∀ i : Fin n, oddPrime i = 5 → e i ∣ 5) :
    RelativePrimeDensity.HasDensity Nat.Prime (fun P ↦ eligible P ∧ ∀ i : Fin n,
      ¬ P ∣ oddPrime i ∧ ∃ x : ZMod P, x ^ e i = oddPrime i)
      (1 / (40 * ∏ i, (e i : ℝ))) := by
  classical
  have : ∀ i : Fin n, NeZero (e i) := fun i ↦ ⟨(Nat.pos_of_dvd_of_pos (he i) (by decide)).ne'⟩
  let p : Fin n → ℕ := fun i ↦ oddPrime i
  let A := fun P : ℕ ↦ P.Prime ∧ P % 10 = 1 ∧ (∃ a : ZMod P, a^10 = 2) ∧
    ∀ i : Fin n, ¬ P ∣ p i ∧ ∃ a : ZMod P, a ^ (e i) = p i
  let f := testPolynomial ℤ p e
  let E := insert 2 (insert 5 (Set.range p))
  have hs := prime_ratio_of_reduction (testPolynomial_monic ℤ p e) A (fun P h ↦ h.1)
    E (((Set.finite_range p).insert _).insert _) (by
      intro P hp hE
      have h2 : P ≠ 2 := fun h ↦ hE (Or.inl h)
      have h3 : P ≠ 5 := fun h ↦ hE (Or.inr (Or.inl h))
      have h10 : ¬ P ∣ 10 := fun h ↦ (hp.dvd_mul.mp (show P ∣ 2*5 from h)).elim
        (fun h ↦ h2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
        (fun h ↦ h3 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hp.ne_one))
      have hunit (i : Fin n) : ¬ P ∣ p i := by
        intro hd
        have eq := ((Nat.dvd_prime (prime_oddPrime _)).mp hd).resolve_left hp.ne_one
        exact hE (Or.inr (Or.inr ⟨i,eq.symm⟩))
      let : Fact P.Prime := ⟨hp⟩
      rw [show reduction P f = testPolynomial (ZMod P) p e from testPolynomial_map ..,
        testPolynomial_splits_iff P h10 p e he]
      simp [A,hp,hunit])
  have hodd (i : Fin n) : p i ≠ 2 := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le (i : ℕ))
    rw [oddPrime_zero] at h
    dsimp [p]
    omega
  have hd := tenth_test_degree p e (fun i ↦ prime_oddPrime _) hodd
    (oddPrime_strictMono.injective.comp Fin.val_injective) he hf
  have hfield : Module.finrank ℚ (FieldOf f) = 40 * ∏ i, e i := by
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

/-- Exact positive finite splitting over the genuine tenth-power eligible population,
including the ramified odd prime five. -/
theorem tenthSplitting : positiveSplitting := by
  classical
  intro n e he
  let f (i : Fin n) := effective (oddPrime i) (e i)
  have hf (i : Fin n) : f i ∣ 10 := effective_dvd (he i) _
  have hf5 (i : Fin n) (h : oddPrime i = 5) : f i ∣ 5 := by
    simpa [f, h] using effective_five_dvd (he i)
  have H := reduced_splitting f hf hf5
  have ev : (fun P ↦ eligible P ∧ ∀ i : Fin n, ¬ P ∣ oddPrime i ∧
      ∃ x : ZMod P, x ^ f i = oddPrime i) =
      (fun P ↦ eligible P ∧ ∀ i : Fin n, ¬ P ∣ oddPrime i ∧
      ∃ x : ZMod P, x ^ e i = oddPrime i) := by
    funext P
    by_cases hp : eligible P
    · simp only [hp, true_and]
      apply propext
      exact forall_congr' (fun i ↦ and_congr_right' (effective_iff hp (he i)))
    · simp [hp]
  rw [ev] at H
  convert H using 1
  have hprod := congrArg ((↑) : ℕ → ℝ) (effective_prod e he)
  push_cast at hprod
  have hc : 0 < correction e := by
    unfold correction
    split
    · exact Nat.gcd_pos_of_pos_right _ (by decide)
    · decide
  have hc' : (correction e : ℝ) ≠ 0 := by positivity
  rw [hprod]
  change _ = 1 / (40 * ∏ i, (f i : ℝ))
  field_simp
  rfl

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.tenthSplitting
