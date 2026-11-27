/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient

/-! # A uniform lower bound for the progression sieve denominator -/

open Finset

namespace RokickiConstant.LeastNonresidueSieve

/-- The squarefree denominator with the primes dividing the progression modulus removed. -/
noncomputable def smallSieveDenominator (M z : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 z).filter (fun d ↦ Squarefree d ∧ d.Coprime M), (d.totient : ℝ)⁻¹

/-- The uniform lower bound, with no constraint on how the level and modulus vary. -/
def smallSieveDenominatorBound : Prop :=
  ∀ M z : ℕ, 0 < M → (harmonic z : ℝ) ≤ M / (M.totient : ℝ) * smallSieveDenominator M z

private noncomputable def reciprocalHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

private theorem prod_prime_factors_inv (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = n / (n.totient : ℝ) := by
  have he := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at he
  rw [Finset.prod_inv_distrib]
  have hphi : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hp : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hphi.ne' he
  apply (eq_div_iff hphi.ne').mpr
  rw [he]
  conv_lhs => rw [mul_comm (n : ℝ), ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

private def roughRadical (M n : ℕ) : ℕ := ∏ p ∈ n.primeFactors \ M.primeFactors, p

private theorem primeFactors_roughRadical (M n : ℕ) :
    (roughRadical M n).primeFactors = n.primeFactors \ M.primeFactors :=
  Nat.primeFactors_prod fun _ h ↦ Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1

private theorem roughRadical_dvd (M n : ℕ) : roughRadical M n ∣ n :=
  (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd n)

private theorem roughRadical_props (M n : ℕ) (hM : 0 < M) :
    0 < roughRadical M n ∧ Squarefree (roughRadical M n) ∧ (roughRadical M n).Coprime M := by
  have hd : roughRadical M n ∣ ∏ p ∈ n.primeFactors, p := prod_dvd_prod_of_subset _ _ _ sdiff_subset
  have hsq := (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd hd
  refine ⟨Nat.pos_of_ne_zero hsq.ne_zero, hsq, Nat.coprime_of_dvd fun p hp hd hpm ↦ ?_⟩
  have hpd : p ∈ (roughRadical M n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  rw [primeFactors_roughRadical] at hpd
  exact (mem_sdiff.mp hpd).2 (Nat.mem_primeFactors.mpr ⟨hp, hpm, hM.ne'⟩)

private theorem harmonic_eq_sum (z : ℕ) :
    (harmonic z : ℝ) = ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
  rw [harmonic]
  push_cast
  have hi : (range z).image (· + 1) = Icc 1 z := by
    ext n
    simp only [mem_image, mem_range, mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hn
      exact ⟨n - 1, by omega, by omega⟩
  rw [← hi, sum_image (fun a _ b _ hab ↦ Nat.add_right_cancel hab)]
  simp [Nat.cast_add]

private theorem fibre_le (M z d : ℕ) (hM : 0 < M)
    (hd : d ∈ (Icc 1 z).filter (fun d ↦ Squarefree d ∧ d.Coprime M)) :
    (∑ n ∈ Icc 1 z with roughRadical M n = d, (n : ℝ)⁻¹) ≤
      (M / (M.totient : ℝ)) * (d.totient : ℝ)⁻¹ := by
  classical
  obtain ⟨hdz, hdS, hdM⟩ := mem_filter.mp hd
  have hd0 : 0 < d := (mem_Icc.mp hdz).1
  let V := (Icc 1 z).filter (fun n ↦ roughRadical M n = d)
  let S := M.primeFactors ∪ d.primeFactors
  have dvd (n : V) : d ∣ n.val := ((mem_filter.mp n.property).2) ▸ roughRadical_dvd M n.val
  have hn (n : V) : n.val ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp n.property).1).1
  have hmul (n : V) : n.val / d * d = n.val := Nat.div_mul_cancel (dvd n)
  have hquot (n : V) : n.val / d ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers_of_primeFactors_subset
    · intro h
      exact hn n (by simpa [h] using (hmul n).symm)
    · intro p hp
      have hpn := Nat.primeFactors_mono
        (show n.val / d ∣ n.val from ⟨d, (hmul n).symm⟩) (hn n) hp
      by_cases h : p ∈ M.primeFactors
      · exact mem_union_left _ h
      · apply mem_union_right
        have he := primeFactors_roughRadical M n.val
        rw [(mem_filter.mp n.property).2] at he
        exact he ▸ mem_sdiff.mpr ⟨hpn, h⟩
  let embed (n : V) : Nat.factoredNumbers S := ⟨n.val / d, hquot n⟩
  have hInject : Function.Injective embed := by
    intro a b h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change a.val / d = b.val / d at he
    rw [← hmul a, ← hmul b, he]
  have hgeom := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocalHom) (fun {p} hp ↦ by
      have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ h) S).2
  change HasSum (fun m : Nat.factoredNumbers S ↦ (m.val : ℝ)⁻¹)
    (∏ p ∈ S with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹) at hgeom
  have hbound : ∑ n ∈ V.attach, ((embed n).val : ℝ)⁻¹ ≤
      ∏ p ∈ S with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [← hgeom.tsum_eq]
    calc
      _ = ∑ n ∈ V.attach.image embed, (n.val : ℝ)⁻¹ :=
        (sum_image (f := fun n : Nat.factoredNumbers S ↦ (n.val : ℝ)⁻¹) hInject.injOn).symm
      _ ≤ _ := hgeom.summable.sum_le_tsum _ (fun p _ ↦ by positivity)
  have hdis : Disjoint M.primeFactors d.primeFactors := by
    apply disjoint_left.mpr
    intro p hpM hpd
    obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpd
    exact hp.not_dvd_one (hdM.gcd_eq_one ▸ Nat.dvd_gcd hpdvd (Nat.mem_primeFactors.mp hpM).2.1)
  have hf : S.filter Nat.Prime = S := by
    apply filter_true_of_mem
    intro p hp
    exact (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  change ∑ n ∈ V, (n : ℝ)⁻¹ ≤ _
  calc
    _ = (d : ℝ)⁻¹ * ∑ n ∈ V.attach, ((embed n).val : ℝ)⁻¹ := by
      rw [mul_sum, ← sum_attach V]
      apply sum_congr rfl
      intro n hn'
      rw [← mul_inv_rev, ← Nat.cast_mul]
      change (n.val : ℝ)⁻¹ = ((n.val / d * d : ℕ) : ℝ)⁻¹
      rw [hmul]
    _ ≤ (d : ℝ)⁻¹ * ∏ p ∈ S with p.Prime, (1 - (p : ℝ)⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      rw [hf, show S = M.primeFactors ∪ d.primeFactors by rfl, prod_union hdis,
        prod_prime_factors_inv M hM, prod_prime_factors_inv d hd0]
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp

/-- Group the harmonic sum by the product of primes outside the progression modulus. -/
theorem harmonic_le_mul_smallSieveDenominator : smallSieveDenominatorBound := by
  classical
  intro M z hM
  let U := (Icc 1 z).filter (fun d ↦ Squarefree d ∧ d.Coprime M)
  have hmaps : ∀ n ∈ Icc 1 z, roughRadical M n ∈ U := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    obtain ⟨hpos, hsq, hcop⟩ := roughRadical_props M n hM
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,
      (Nat.le_of_dvd hlo (roughRadical_dvd M n)).trans hhi⟩, hsq, hcop⟩
  rw [harmonic_eq_sum, ← sum_fiberwise_of_maps_to hmaps]
  change _ ≤ M / (M.totient : ℝ) * ∑ d ∈ U, (d.totient : ℝ)⁻¹
  rw [mul_sum]
  exact sum_le_sum fun d hd ↦ fibre_le M z d hM hd

/-- The denominator grows at least logarithmically, uniformly with the exact
progression factor φ(M)/M. -/
theorem log_le_smallSieveDenominator (M z : ℕ) (hM : 0 < M) :
    ((M.totient : ℝ) / M) * Real.log ((z : ℝ) + 1) ≤ smallSieveDenominator M z := by
  have hphi : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlog : Real.log ((z : ℝ) + 1) ≤ (harmonic z : ℝ) := by
    exact_mod_cast log_add_one_le_harmonic z
  have h := mul_le_mul_of_nonneg_left
    (hlog.trans (harmonic_le_mul_smallSieveDenominator M z hM))
    (show 0 ≤ (M.totient : ℝ) / M by positivity)
  rw [← mul_assoc, show (M.totient : ℝ) / M * ((M : ℝ) / M.totient) = 1 by field_simp,
    one_mul] at h
  exact h

end RokickiConstant.LeastNonresidueSieve

#print axioms RokickiConstant.LeastNonresidueSieve.harmonic_le_mul_smallSieveDenominator
#print axioms RokickiConstant.LeastNonresidueSieve.log_le_smallSieveDenominator
