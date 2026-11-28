/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic.NormNum

/-! # Separating rational prime radicals by unramified valuations -/

open NumberField IsDedekindDomain
open scoped NumberField WithZero
namespace RokickiConstant.DyadicNonresidue

/-- A rational prime outside the absolute discriminant admits a normalized valuation
on the number field that distinguishes its exponent from every other rational prime. -/
theorem exists_prime_valuation (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr K) :
    ∃ v : Valuation K ℤᵐ⁰, ∀ q : ℕ, q.Prime →
      v (q : K) = if q = p then WithZero.exp (-1 : ℤ) else 1 := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hip : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hI : I.IsPrime := (Ideal.span_singleton_prime hip.ne_zero).mpr hip
  have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hip.ne_zero
  let : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨P,hP,hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let : P.IsMaximal := hP
  let : P.LiesOver I := hPI
  have hu : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hip).mp hd P hP hPI
  have e : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one P ℤ
  have hm : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [I,Ideal.map_span,Set.image_singleton]
  have hm0 : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hm,ne_eq,Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hm0 (Ideal.map_le_of_le_comap (P.over_def I).le)
  let w : HeightOneSpectrum (𝓞 K) := ⟨P,hP.isPrime,hP0⟩
  refine ⟨w.valuation K,?_⟩
  intro q hq
  rw [← map_natCast (algebraMap (𝓞 K) K),w.valuation_of_algebraMap]
  by_cases h : q = p
  · subst q
    simp only [ite_true, eq_self]
    rw [w.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp.ne_zero)]
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P hm0,hm] at e
    change WithZero.exp (-((multiplicity P (Ideal.span {(p : 𝓞 K)}) : ℕ) : ℤ)) = _
    rw [e]
    rfl
  · simp only [h, if_false]
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have H : (q : ℤ) ∈ I := (Ideal.mem_of_liesOver P I (q : ℤ)).mpr (by simpa [w] using hm)
    have hdvd : p ∣ q := by exact_mod_cast Ideal.mem_span_singleton.mp H
    exact h (((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one).symm

/-- A power relation in a number field forces each exponent at an unramified rational
prime to be divisible by the power, even when the other radicands ramify. -/
theorem dvd_exponent_of_unramified_prime {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (e : ι → ℕ) (d : ℕ) {x : K} (hx : x ^ d = ∏ j, (p j : K) ^ e j)
    (i : ι) (hd : ¬ (p i : ℤ) ∣ NumberField.discr K) : d ∣ e i := by
  classical
  obtain ⟨v,hv⟩ := exists_prime_valuation K (hp i) hd
  have h := congrArg v hx
  simp only [map_pow,map_prod] at h
  rw [Finset.prod_eq_single i] at h
  · rw [hv (p i) (hp i)] at h
    simp only [ite_true, eq_self] at h
    have H := congrArg WithZero.log h
    simp [WithZero.log_pow] at H
    exact_mod_cast (show (d : ℤ) ∣ (e i : ℤ) from ⟨-WithZero.log (v x),by linarith⟩)
  · intro j _ hj
    simp [hv _ (hp j),hinj.ne hj]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Every odd rational prime is unramified in a dyadic cyclotomic field. -/
theorem odd_prime_not_dvd_dyadic_discr (k : ℕ) {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    ¬ (q : ℤ) ∣ NumberField.discr (CyclotomicField (2 ^ k) ℚ) := by
  let K := CyclotomicField (2 ^ k) ℚ
  let : Algebra ℚ K := CyclotomicField.algebra (2 ^ k) ℚ
  have H := IsCyclotomicExtension.Rat.discr_prime_pow 2 k K
  change ¬ (q : ℤ) ∣ NumberField.discr K
  rw [H]
  have hp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · have hh := hp.dvd_of_dvd_pow h
    exact hp.not_isUnit (isUnit_of_dvd_unit hh (by norm_num))
  · have hh := hp.dvd_of_dvd_pow h
    exact h2 (((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hh)).resolve_left hq.ne_one)

/-- Odd exponent coordinates remain independent at every dyadic cyclotomic level. -/
theorem dvd_exponent_of_dyadic_prime (k : ℕ) {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (e : ι → ℕ) (d : ℕ) {x : CyclotomicField (2 ^ k) ℚ}
    (hx : x ^ d = ∏ j, (p j : CyclotomicField (2 ^ k) ℚ) ^ e j)
    (i : ι) (h2 : p i ≠ 2) : d ∣ e i :=
  dvd_exponent_of_unramified_prime p hp hinj e d hx i (odd_prime_not_dvd_dyadic_discr k (hp i) h2)

end RokickiConstant.DyadicNonresidue
