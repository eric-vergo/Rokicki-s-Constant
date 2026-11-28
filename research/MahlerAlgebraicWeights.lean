/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import research.MahlerAlgebraicNormalization
import research.MahlerResidueWeights

/-! # Formal prime-series dilations for algebraic weights -/

open scoped NumberField

namespace RokickiConstant

private theorem exists_residue_ideal (L : Type) [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P ≠ ⊥ ∧ (p : 𝓞 L) ∈ P := by
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : J.IsMaximal := (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  obtain ⟨P, hm, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) J
  have hj : (p : ℤ) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have hpP : (p : 𝓞 L) ∈ P := by
    have hh : (p : ℤ) ∈ P.under ℤ := hP.over ▸ hj
    simpa using (show algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P from hh)
  refine ⟨P, hm, ?_, hpP⟩
  rintro rfl
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp hpP)

/-- An algebraic weight stream, embedded in any coefficient field, admits no
inhomogeneous linear Mahler relation at any integer radix at least two. -/
theorem ShiuHypothesis.independentNativeWeightDilates_of_numberField {L K : Type}
    [Field L] [NumberField L] [Field K] {q b : ℕ} [NeZero q] (h : ShiuHypothesis q)
    (hb : 2 ≤ b) (ι : L →+* K) (w : (ZMod q)ˣ → L) {u v : (ZMod q)ˣ}
    (huv : w u ≠ w v) : IndependentNativeWeightDilates K b (by omega) (ι ∘ w) := by
  classical
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  obtain ⟨P, hm, hP₀, hpin⟩ := exists_residue_ideal L hp
  let k := (𝓞 L) ⧸ P
  let red := Ideal.Quotient.mk P
  have : P.IsMaximal := hm
  let : Field k := Ideal.Quotient.field P
  have : Finite k := P.finiteQuotientOfFreeOfNeBot hP₀
  have : CharP k p := (CharP.charP_iff_prime_eq_zero (R := k) hp).mpr (by
    change (p : (𝓞 L) ⧸ P) = 0
    rw [← map_natCast (Ideal.Quotient.mk P) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hpin)
  obtain ⟨c, hc, a, ha, j, hj⟩ := exists_integral_weights_outside_ideal P hm.ne_top
    (fun i ↦ w i - w u) ⟨v, sub_ne_zero.mpr huv.symm⟩
  have hau : a u = 0 := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rw [ha, sub_self, mul_zero, map_zero]
  have hred : red (a j) ≠ red (a u) := by
    rw [hau, map_zero]
    exact fun hz ↦ hj ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  let inc := ι.comp (algebraMap (𝓞 L) L)
  have hinc : Function.Injective inc := ι.injective.comp (IsFractionRing.injective (𝓞 L) L)
  have hn := h.independentNativeWeightDilates_of_residue hp hb hpb red
    Ideal.Quotient.mk_surjective inc hinc a hred
  have hc' : ι c ≠ 0 := (map_ne_zero ι).mpr hc
  convert hn.affine (inv_ne_zero hc') (ι (w u)) using 1
  funext i
  change ι (w i) = (ι c)⁻¹ * ι (algebraMap (𝓞 L) L (a i)) + ι (w u)
  rw [ha, map_mul, map_sub, inv_mul_cancel_left₀ hc']
  ring

/-- The basis-free statement for algebraic values in an arbitrary characteristic-zero field. -/
theorem ShiuHypothesis.independentNativeWeightDilates_of_isAlgebraic {K : Type} [Field K]
    [CharZero K] {q b : ℕ} [NeZero q] (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (w : (ZMod q)ˣ → K) (hw : ∀ u, IsAlgebraic ℚ (w u)) {u v : (ZMod q)ˣ}
    (huv : w u ≠ w v) : IndependentNativeWeightDilates K b (by omega) w := by
  let L := IntermediateField.adjoin ℚ (Set.range w)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun _ ⟨u, hu⟩ ↦ hu ▸ (hw u).isIntegral)
  have : NumberField L := {}
  let z (i : (ZMod q)ˣ) : L := ⟨w i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  exact h.independentNativeWeightDilates_of_numberField hb L.val.toRingHom z
    (fun he : z u = z v ↦ huv (congrArg Subtype.val he))

/-- The native prime series of every nonprincipal complex Dirichlet character has
independent dilations, including when the character is imprimitive. -/
theorem ShiuHypothesis.independentNativeWeightDilates_complexCharacter {q b : ℕ} [NeZero q]
    (h : ShiuHypothesis q) (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    IndependentNativeWeightDilates (q := q) ℂ b (by omega) (fun u ↦ χ (u : ZMod q)) := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  apply h.independentNativeWeightDilates_of_isAlgebraic hb _ _ (u := u) (v := 1)
  · simpa using hu
  · intro a
    have he : χ (a : ZMod q) ^ Nat.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    exact (IsIntegral.of_pow (R := ℚ) Nat.card_pos (he ▸ isIntegral_one)).isAlgebraic

/-- The principal character has the geometric native series at every modulus. -/
theorem nativeWeightSeries_principal_mul_one_sub_X (q : ℕ) [NeZero q] :
    nativeWeightSeries (q := q) (fun u ↦ (1 : DirichletCharacter ℂ q) (u : ZMod q)) *
      (1 - PowerSeries.X) = PowerSeries.X := by
  have h : (fun n ↦ (1 : DirichletCharacter ℂ q) ((coprimePrimeUnit q n : (ZMod q)ˣ) : ZMod q)) =
      (1 : ℕ → ℂ) := by
    funext n
    exact MulChar.one_apply_coe _
  change (PowerSeries.X * PowerSeries.mk _) * _ = _
  rw [show ((fun u : (ZMod q)ˣ ↦ (1 : DirichletCharacter ℂ q) (u : ZMod q)) ∘ coprimePrimeUnit q) =
    (1 : ℕ → ℂ) from h, mul_assoc, PowerSeries.mk_one_mul_one_sub_eq_one, mul_one]

end RokickiConstant
