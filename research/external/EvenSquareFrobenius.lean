/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticPolynomialDensity
import research.external.EvenSquareRotation
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # A Frobenius criterion for even-power splitting fields -/

open Polynomial NumberField Chebotarev Erdos980.NaturalChebotarev
open RokickiConstant.IntegralSplitting
namespace RokickiConstant.EvenSquares

private theorem no_collision {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    {n : ℕ} (φ : R →+* k) (hn : (n : k) ≠ 0) {x y : R} (he : x ^ n = y ^ n)
    (hy : φ y ≠ 0) (h : φ x = φ y) : x = y := by
  by_contra hne
  have hg := geom_sum₂_mul x y n
  rw [he, sub_self] at hg
  have hz := congrArg φ ((mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne))
  simp only [map_sum, map_mul, map_pow, h, geom_sum₂_self, map_zero] at hz
  exact mul_ne_zero hn (pow_ne_zero _ hy) hz

/-- A single automorphism for every binomial with nonzero constant term modulo p.
The criterion for fixing a root is exactly the finite-field power criterion. -/
theorem exists_power_frobenius (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    ∃ σ : Gal(K/ℚ), ∀ (n : ℕ), 1 < n → p % n = 1 → ∀ (d : ℤ), (d : ZMod p) ≠ 0 →
      ∀ x : K, x ^ n = d → (σ x = x ↔ (d : ZMod p) ^ (p / n) = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : (SplitTransfer.rationalIdeal p).IsPrime := SplitTransfer.rationalIdeal_isPrime hp
  have h0 : SplitTransfer.rationalIdeal p ≠ ⊥ := by
    intro h
    have hn := congrArg Ideal.absNorm h
    rw [SplitTransfer.absNorm_rationalIdeal, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn
  obtain ⟨P, hP, hlo, hP0⟩ := exists_prime_liesOver ℚ K _ h0
  let : P.IsPrime := hP
  let : P.IsMaximal := hP.isMaximal hP0
  let : P.LiesOver (SplitTransfer.rationalIdeal p) := hlo
  let : Finite (𝓞 K ⧸ P) := P.finiteQuotientOfFreeOfNeBot hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have hp0 : (↑(p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem]
    simpa only [map_natCast] using (Ideal.mem_of_liesOver (P := P)
      (p := SplitTransfer.rationalIdeal p)
      (↑(p : ℕ) : 𝓞 ℚ)).mp (Ideal.subset_span (by simp))
  let : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  let σ : Gal(K/ℚ) := arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hσ : IsArithFrobAt (𝓞 ℚ) σ P :=
    IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hc : Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hlo.over.symm,
      SplitTransfer.absNorm_rationalIdeal]
  let ψ : ZMod p →+* (𝓞 K ⧸ P) := ZMod.castHom dvd_rfl _
  have hne {d : ℤ} (hd : (d : ZMod p) ≠ 0) : (d : 𝓞 K ⧸ P) ≠ 0 := by
    rw [← map_intCast ψ, ← map_zero ψ]
    exact ψ.injective.ne hd
  refine ⟨σ, ?_⟩
  intro n hn hpn d hd x hx
  have hnp : n < p := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [h, Nat.mod_self] at hpn; contradiction
    · rw [Nat.mod_eq_of_lt h] at hpn
      exact hp.ne_one hpn
  have hn₀ : (n : 𝓞 K ⧸ P) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff _ p n).mp (Nat.not_dvd_of_pos_of_lt (by omega) hnp)
  let y : 𝓞 K := ⟨x, IsIntegral.of_pow (n := n) (by omega) (by rw [hx]; exact isIntegral_intCast d)⟩
  have hy : y ^ n = d := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_intCast]
    exact hx
  have hy₀ : φ y ≠ 0 := by
    intro h
    have he := congrArg φ hy
    rw [map_pow, h, zero_pow (by omega : n ≠ 0), map_intCast] at he
    exact hne hd he.symm
  let z := RingOfIntegers.mapRingEquiv σ.toRingEquiv y
  have hz : z ^ n = y ^ n := by
    unfold z
    rw [← map_pow, hy, map_intCast]
  have hφ : φ z = φ y * ψ ((d : ZMod p) ^ (p / n)) := by
    have e : φ z = φ y ^ p := by rw [← hc]; exact hσ.mk_apply y
    have he : p = n * (p / n) + 1 := by rw [← hpn, Nat.add_comm, Nat.mod_add_div]
    rw [e, map_pow, map_intCast]
    conv_lhs => arg 2; rw [he]
    rw [pow_succ', pow_mul, ← map_pow, hy, map_intCast]
  constructor
  · intro he
    have hzy : z = y := RingOfIntegers.ext_iff.mpr he
    rw [hzy] at hφ
    apply ψ.injective
    rw [map_one]
    exact mul_left_cancel₀ hy₀ (hφ.symm.trans (mul_one _).symm)
  · intro he
    rw [he, map_one, mul_one] at hφ
    exact congrArg (fun a : 𝓞 K ↦ (a : K)) (no_collision φ hn₀ hz hy₀ hφ)

end RokickiConstant.EvenSquares
