/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticPolynomialDegree
import research.external.QuarticPolynomialDensity
import research.QuarticPositivePatterns
import research.QuarticBias

/-! # Unconditional joint quartic splitting over the eligible rational primes -/

open Filter Finset Erdos980 Erdos980.NaturalChebotarev
open scoped Topology
namespace RokickiConstant.QuarticNonresidue

private abbrev Selected {n : ℕ} (r : Fin n → RadicalTest) (u : RadicalTest) := {i // r i = u}

private noncomputable def selectedPrime {n : ℕ} {r : Fin n → RadicalTest} {u : RadicalTest}
    (i : Selected r u) := oddPrime i.val

private theorem selected_injective {n : ℕ} (r : Fin n → RadicalTest) :
    Function.Injective (Sum.elim
      (fun i : Option (Selected r .fourth) ↦ i.elim 2 selectedPrime)
      (selectedPrime : Selected r .square → ℕ)) := by
  have h2 (i : Fin n) : 2 < oddPrime i := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le (i:ℕ))
    rw [oddPrime_zero] at h
    omega
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      cases x <;> cases y <;> simp_all [selectedPrime, oddPrime_strictMono.injective.eq_iff] <;> grind
    | inr y =>
      cases x <;> simp_all [selectedPrime, oddPrime_strictMono.injective.eq_iff] <;> grind
  | inr x =>
    cases y with
    | inl y =>
      cases y <;> simp_all [selectedPrime, oddPrime_strictMono.injective.eq_iff] <;> grind
    | inr y =>
      have he := oddPrime_strictMono.injective h
      exact congrArg Sum.inr (Subtype.ext (Fin.ext he))

private theorem weight_prod {n : ℕ} (r : Fin n → RadicalTest) :
    (∏ i, (r i).weight) =
      ((4:ℝ)^Fintype.card (Selected r .fourth) * 2^Fintype.card (Selected r .square))⁻¹ := by
  have he (i : Fin n) : (r i).weight =
      (if r i = .fourth then (1/4 : ℝ) else 1) * (if r i = .square then (1/2 : ℝ) else 1) := by
    cases h : r i <;> norm_num [RadicalTest.weight,
      show RadicalTest.unit ≠ .fourth by decide, show RadicalTest.unit ≠ .square by decide,
      show RadicalTest.square ≠ .fourth by decide, show RadicalTest.fourth ≠ .square by decide]
  simp_rw [he]
  rw [prod_mul_distrib]
  have hc (u : RadicalTest) (v : ℝ) :
      (∏ i, if r i = u then v else 1) = v ^ Fintype.card (Selected r u) := by
    rw [← Finset.prod_filter]
    simp [Fintype.card_subtype]
  rw [hc,hc]
  simp [mul_comm]

private def testEvent {n : ℕ} (r : Fin n → RadicalTest) (P : ℕ) : Prop :=
  Eligible P ∧ ∀ i : Fin n, (r i).holds P (oddPrime i)

private theorem scaled_positive {n : ℕ} (r : Fin n → RadicalTest) :
    Tendsto (fun X ↦ (count (fun P ↦ ∀ i : Fin n, (r i).holds P (oddPrime i)) X : ℝ) /
      erdos980Scale X) atTop (𝓝 ((1/8 : ℝ) * ∏ i, (r i).weight)) := by
  classical
  let p := (selectedPrime : Selected r .fourth → ℕ)
  let q := (selectedPrime : Selected r .square → ℕ)
  let f := mixedPolynomial ℤ p q
  have hmap : IntegralSplitting.rationalModel f = mixedPolynomial ℚ p q := mixedPolynomial_map ..
  have hd := absolute_mixed_degree p q (fun i ↦ prime_oddPrime _) (fun j ↦ prime_oddPrime _)
    (selected_injective r)
  have hm : f.Monic := mixedPolynomial_monic' ..
  let E : Set ℕ := insert 2 (Set.range fun i : Fin n ↦ oddPrime i)
  have he : E.Finite := (Set.finite_range _).insert 2
  have H := IntegralSplitting.prime_ratio_of_reduction hm (testEvent r)
    (fun P h ↦ h.1.1) E he (by
      intro P hP hPE
      let _ : Fact P.Prime := ⟨hP⟩
      have h2 : P ≠ 2 := fun h ↦ hPE (by simp [E,h])
      have hu (i : Fin n) : ¬ P ∣ oddPrime i := by
        intro hdvd
        have eq := (Nat.dvd_prime (prime_oddPrime i)).mp hdvd
        exact eq.elim (fun e ↦ hP.ne_one e) (fun e ↦ hPE (Or.inr ⟨i,e.symm⟩))
      rw [show IntegralSplitting.reduction P f = mixedPolynomial (ZMod P) p q from mixedPolynomial_map ..,
        mixedPolynomial_splits_iff _ h2]
      constructor
      · rintro ⟨hmod,htwo,hfull,hsq⟩
        refine ⟨⟨hP,hmod,htwo⟩,fun i ↦ ?_⟩
        cases e : r i with
        | unit => exact ⟨hu i,trivial⟩
        | fourth => exact ⟨hu i,hfull ⟨i,e⟩⟩
        | square => exact ⟨hu i,hsq ⟨i,e⟩⟩
      · rintro ⟨⟨_,hmod,htwo⟩,hs⟩
        refine ⟨hmod,htwo,fun i ↦ ?_,fun j ↦ ?_⟩
        · have h := hs i.val
          rw [i.property] at h
          exact h.2
        · have h := hs j.val
          rw [j.property] at h
          exact h.2)
  have hD : (Module.finrank ℚ (IntegralSplitting.FieldOf f) : ℝ)⁻¹ =
      (1/8 : ℝ) * ∏ i, (r i).weight := by
    change (Module.finrank ℚ (IntegralSplitting.rationalModel f).SplittingField : ℝ)⁻¹ = _
    rw [hmap,hd,weight_prod]
    push_cast
    ring
  rw [← hD]
  apply H.congr'
  filter_upwards with X
  congr 3
  unfold primeCount count testEvent
  congr 1
  ext P
  simp [Eligible, and_assoc]

/-- Every finite positive pattern has its expected relative density among eligible primes. -/
theorem positiveSplittingLaw : PositiveSplittingLaw := by
  intro n r
  let noTests : Fin 0 → RadicalTest := Fin.elim0
  have hbase : Tendsto (fun X ↦ (count (fun _ ↦ True) X : ℝ) / erdos980Scale X)
      atTop (𝓝 (1/8 : ℝ)) := by simpa using scaled_positive noTests
  have H := (scaled_positive r).div hbase (by norm_num)
  have e : ((1/8 : ℝ) * ∏ i, (r i).weight) / (1/8) = ∏ i, (r i).weight := by ring
  rw [e] at H
  apply H.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  exact div_div_div_cancel_right₀ hX _ _

/-- Unconditional finite quartic splitting law on the prepared Lean pin. -/
theorem finiteSplittingLaw : FiniteSplittingLaw := finiteSplittingLaw_of_positive positiveSplittingLaw

/-- The conditional probability among quartic-eligible primes with distinct failures. -/
theorem strictClassThreeLimit :
    Tendsto (fun X ↦ (count strictClassThree X : ℝ) / count distinctFailures X) atTop
      (𝓝 (3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4))) :=
  strict_class_three_limit finiteSplittingLaw

end RokickiConstant.QuarticNonresidue
