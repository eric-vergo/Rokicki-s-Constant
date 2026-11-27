/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterOrbitWeights

/-! # Rational independence of exact-order sums of complex prime character series -/

open Finset
namespace RokickiConstant

variable {q b : ℕ} [NeZero q]

private theorem sum_prime_readings_eq_weighted (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q)
    (T : Finset ℕ) (w : (ZMod q)ˣ → ℤ) (hw : ∀ u : (ZMod q)ˣ, (w u : ℂ) = ∑ j ∈ T, (χ ^ j) u) :
    (∑ j ∈ T, ∑' n : ℕ, (χ ^ j) (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)) =
      ((Real.weightedResidueConstant q b (fun u ↦ (w u : ℚ)) : ℝ) : ℂ) := by
  rw [Real.weightedResidueConstant_eq_sum hb, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Rat.cast_intCast, Complex.ofReal_intCast, hw, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun u ↦ (χ ^ j) u)

/-- A power orbit is a real number: every digit is an integer. -/
theorem characterOrbitReading_eq_integerWeightedSum (hb : 2 ≤ b)
    (χ : DirichletCharacter ℂ q) (hχ : 0 < orderOf χ) {e : ℕ} (he : 0 < e) :
    ∃ w : (ZMod q)ˣ → ℤ, characterOrbitReading χ b e =
      ((Real.weightedResidueConstant q b (fun u ↦ (w u : ℚ)) : ℝ) : ℂ) := by
  classical
  choose w hw using exists_int_sum_characterPowers χ hχ he
  exact ⟨w, sum_prime_readings_eq_weighted hb χ _ w hw⟩

/-- The order-one orbit consists of the principal character and gives the geometric sum. -/
theorem characterOrbitReading_one (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q)
    (hχ : 0 < orderOf χ) : characterOrbitReading χ b 1 = 1 / ((b : ℂ) - 1) := by
  classical
  have hfilter : (range (orderOf χ)).filter (fun j ↦ orderOf (χ ^ j) = 1) = {0} := by
    ext j
    simp only [mem_filter, mem_range, orderOf_eq_one_iff, mem_singleton]
    constructor
    · rintro ⟨hj, hp⟩
      exact pow_injOn_Iio_orderOf (x := χ) hj hχ (by simpa using hp)
    · rintro rfl
      exact ⟨hχ, pow_zero _⟩
  simp only [characterOrbitReading, hfilter, sum_singleton, pow_zero, MulChar.one_apply_coe]
  have h := tsum_comp_coprimePrimeUnit_div_pow (q := q) hb (fun _ ↦ (1 : ℂ))
  simp only [one_mul, ← Complex.ofReal_sum, Real.sum_unitClassConstant hb] at h
  push_cast at h
  exact h

/-- The exact-order orbit sums of a complex prime character have full rational rank. -/
theorem ShiuHypothesis.characterOrbitRank (H : ShiuHypothesis q) (hb : 2 ≤ b)
    (χ : DirichletCharacter ℂ q) (hχ : 0 < orderOf χ) : CharacterOrbitRank χ b := by
  classical
  let I := ↥(orderOf χ).divisors
  let J := Fin (orderOf χ)
  let ord (j : J) : I := ⟨orderOf (χ ^ (j : ℕ)), Nat.mem_divisors.mpr
    ⟨orderOf_pow_dvd _, hχ.ne'⟩⟩
  let v (j : J) (u : (ZMod q)ˣ) : ℂ := (χ ^ (j : ℕ)) u
  have ho (j : J) (e : I) : ord j = e ↔ orderOf (χ ^ (j : ℕ)) = e := Subtype.ext_iff
  have hw (e : I) (u : (ZMod q)ˣ) : ∃ z : ℤ, (z : ℂ) = ∑ j : J with ord j = e, v j u := by
    obtain ⟨z, hz⟩ := exists_int_sum_characterPowers χ hχ (Nat.pos_of_mem_divisors e.property) u
    exact ⟨z, by simpa [sum_filter, sum_range, v, ho] using hz⟩
  choose w hw using hw
  have hr (e : I) : characterOrbitReading χ b e =
      ∑ u : (ZMod q)ˣ, (w e u : ℂ) * Real.unitClassConstant q b u := by
    simp_rw [hw, sum_mul]
    rw [sum_comm]
    have hv (j : J) := tsum_comp_coprimePrimeUnit_div_pow hb (v j)
    simp only [characterOrbitReading, sum_filter, sum_range, ho]
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact hv j
    · rfl
  rw [CharacterOrbitRank, Fintype.linearIndependent_iff]
  intro c hc
  let a (u : (ZMod q)ˣ) : ℚ := ∑ e : I, c e * (w e u : ℚ)
  have ha (u : (ZMod q)ˣ) : a u = 0 := by
    apply (Fintype.linearIndependent_iff.mp (H.linearIndependent_rat_unitClassConstant hb)) a _ u
    apply Complex.ofReal_injective
    rw [show Complex.ofReal (∑ u, a u • Real.unitClassConstant q b u) =
      ∑ e : I, c e • characterOrbitReading χ b e by
        simp only [hr, a, Rat.smul_def, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast,
          Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, mul_sum, sum_mul, mul_assoc]
        exact sum_comm]
    exact hc
  have hl : LinearIndependent ℂ v := by
    have hi : Function.Injective (fun j : J ↦ unitsMonoidHom (χ ^ (j : ℕ))) :=
      unitsMonoidHom_injective.comp fun i j hij ↦ Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hij)
    have hfun : v = (fun m : (ZMod q)ˣ →* ℂ ↦ (m : (ZMod q)ˣ → ℂ)) ∘
        (fun j : J ↦ unitsMonoidHom (χ ^ (j : ℕ))) := by
      funext j u
      exact (unitsMonoidHom_apply _ _).symm
    rw [hfun]
    exact
      (linearIndependent_monoidHom (ZMod q)ˣ ℂ).comp _ hi
  have hz : ∑ j : J, (c (ord j) : ℂ) • v j = 0 := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    calc
      _ = ∑ e : I, ∑ j : J with ord j = e, (c e : ℂ) * v j u := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ord) (t := univ)
          (fun _ _ ↦ mem_univ _) (fun j ↦ (c (ord j) : ℂ) * v j u)]
        apply sum_congr rfl
        intro e _
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = (a u : ℂ) := by simp [a, ← mul_sum, ← hw]
      _ = 0 := by rw [ha, Rat.cast_zero]
  intro e
  obtain ⟨n, hn⟩ : ∃ j : J, ord j = e := by
    have hd := Nat.dvd_of_mem_divisors e.property
    let n := orderOf χ / (e : ℕ)
    refine ⟨⟨n % orderOf χ, Nat.mod_lt _ hχ⟩, Subtype.ext ?_⟩
    exact (congrArg orderOf (pow_mod_orderOf χ n)).trans (orderOf_pow_orderOf_div hχ.ne' hd)
  have hh := Fintype.linearIndependent_iff.mp hl (fun j ↦ (c (ord j) : ℂ)) hz n
  rw [hn] at hh
  exact_mod_cast hh

/-- Every nonprincipal orbit reading has irrational real part. -/
theorem ShiuHypothesis.irrational_re_characterOrbitReading (H : ShiuHypothesis q) (hb : 2 ≤ b)
    (χ : DirichletCharacter ℂ q) (hχ : 0 < orderOf χ) {e : ℕ}
    (he : e ∣ orderOf χ) (he' : 1 < e) : Irrational (characterOrbitReading χ b e).re := by
  obtain ⟨w, hw⟩ := characterOrbitReading_eq_integerWeightedSum hb χ hχ (by omega : 0 < e)
  rintro ⟨r, hr⟩
  let i : ↥(orderOf χ).divisors := ⟨e, Nat.mem_divisors.mpr ⟨he, hχ.ne'⟩⟩
  let j : ↥(orderOf χ).divisors := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hχ.ne'⟩⟩
  have hl := H.characterOrbitRank hb χ hχ
  have hij := hl.eq_of_smul_apply_eq_smul_apply 1 (r * (b - 1)) i j one_ne_zero (by
    change (1 : ℚ) • characterOrbitReading χ b e = _ • characterOrbitReading χ b 1
    rw [one_smul, characterOrbitReading_one hb χ hχ, hw]
    rw [hw] at hr
    simp only [Complex.ofReal_re] at hr
    rw [← hr]
    push_cast
    rw [Rat.smul_def]
    push_cast
    have hb' : (b : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : b ≠ 1))
    field_simp [hb'])
  exact (by omega : e ≠ 1) (congrArg Subtype.val hij)

end RokickiConstant
