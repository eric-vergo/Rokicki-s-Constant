/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # From transcendence modulo a prime to transcendence in characteristic zero

Let `f` be a power series with integer coefficients and `p` a prime. This file proves that if the
reduction of `f` modulo `p` is transcendental over the rational function field `𝔽ₚ(X)`, then the
image of `f` in `K⟦X⟧` is transcendental over `K(X)` for every field `K` of characteristic zero.
For the same hypothesis, `1` and the dilations `f(X ^ (p ^ e))`, `e ∈ ℕ`, are linearly independent
over `K(X)`. Hence `f` satisfies no linear Mahler equation in base `p ^ s`, `s ≥ 1`, of any order,
even with a rational right-hand side.

## The transfer

Everything rests on one elementary principle for a family `v` of integer power series:
if the reductions of the `v i` modulo `p` are linearly independent over `𝔽ₚ`, then their images
are linearly independent over every domain `K` of characteristic zero
(`RokickiConstant.linearIndependent_map_of_zmod`). For a finite family, each nonzero coefficient
vector over `𝔽ₚ` is detected by some coefficient row. Since `𝔽ₚ` is finite, finitely many rows
give an injective matrix `A` modulo `p`. Choose a left inverse modulo `p` and lift its entries to
the integers. The integer matrix `B * A` reduces to the identity, so its determinant is nonzero.
The image of this determinant in `K` is nonzero, and therefore the columns of `A` stay
independent over `K`.

Linear independence over `K[X]` is equivalent to linear independence over `K` of the products
`X ^ h * v i`; by clearing denominators, this is in turn equivalent to independence over `K(X)` of
the Laurent series. Transcendence of `x` is independence of its powers `x ^ j`. For the Mahler
statement, the Frobenius identity `g(X ^ (p ^ e)) = g ^ (p ^ e)` over `𝔽ₚ` turns the dilations
into distinct powers of the reduction.

## Main results

* `RokickiConstant.linearIndependent_map_of_zmod`: independence modulo `p` transfers to every
  characteristic-zero domain.
* `RokickiConstant.linearIndependent_ratFunc_of_zmod`: the same over the rational function
  fields, for Laurent series.
* `RokickiConstant.transcendental_polynomial_of_zmod`: transcendence modulo `p` gives
  transcendence over `K[X]` for every characteristic-zero domain `K`, including `ℤ`.
* `RokickiConstant.transcendental_ratFunc_of_zmod`: transcendence modulo `p` gives transcendence
  over `K(X)` for every field `K` of characteristic zero.
* `RokickiConstant.expand_prime_pow_eq_pow`: the Frobenius identity for power series over `𝔽ₚ`.
* `RokickiConstant.linearIndependent_expand_of_zmod`: `1` and all `f(X ^ (p ^ e))` are linearly
  independent over `K(X)`.
* `RokickiConstant.eq_zero_of_mahler_of_zmod`: every linear Mahler relation in base `p ^ s`,
  `s ≥ 1`, with rational coefficients and rational right-hand side is zero.
-/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant

variable {ι : Type*}

section Transfer

variable (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] [IsDomain K] [CharZero K]

/-- The transfer principle for a finite family. -/
theorem linearIndependent_map_of_zmod_of_finite [Finite ι] (v : ι → ℤ⟦X⟧)
    (h : LinearIndependent (ZMod p) fun i ↦ map (Int.castRingHom (ZMod p)) (v i)) :
    LinearIndependent K fun i ↦ map (Int.castRingHom K) (v i) := by
  classical
  have := Fintype.ofFinite ι
  have hrow : ∀ c : ι → ZMod p, c ≠ 0 →
      ∃ n, ∑ i, c i * ((coeff n (v i) : ℤ) : ZMod p) ≠ 0 := by
    intro c hc
    by_contra! H
    refine hc (funext <| Fintype.linearIndependent_iff.mp h c ?_)
    ext n
    simpa [coeff_map, map_sum] using H n
  choose! row hrow using hrow
  let N := (Finset.univ : Finset (ι → ZMod p)).sup row + 1
  let A : Matrix (Fin N) ι ℤ := Matrix.of fun n i ↦ coeff (n : ℕ) (v i)
  have hinj : LinearMap.ker (Matrix.toLin' (A.map (Int.castRingHom (ZMod p)))) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have hlt : row c < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ c))
    apply hrow c hne
    simpa [Matrix.mulVec, dotProduct, A, Matrix.map_apply, Matrix.of_apply, mul_comm] using
      congrFun hc ⟨row c, hlt⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let B : Matrix ι (Fin N) ℤ := Matrix.of fun i n ↦ ((LinearMap.toMatrix' g i n).val : ℤ)
  have hB : B.map (Int.castRingHom (ZMod p)) = LinearMap.toMatrix' g := by
    ext i n
    simp [B, Matrix.map_apply, Matrix.of_apply]
  have hBA : (B * A).map (Int.castRingHom (ZMod p)) = 1 := by
    rw [Matrix.map_mul, hB, ← LinearMap.toMatrix'_toLin' (A.map _), ← LinearMap.toMatrix'_comp,
      hg, LinearMap.toMatrix'_id]
  have hdet : (B * A).det ≠ 0 := by
    intro h0
    have := congrArg (Int.castRingHom (ZMod p)) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hBA, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hAc : (A.map (Int.castRingHom K)).mulVec c = 0 := by
    ext n
    simpa [Matrix.mulVec, dotProduct, A, Matrix.map_apply, Matrix.of_apply, coeff_map, map_sum,
      mul_comm] using congrArg (coeff (n : ℕ)) hc
  have hM : ((B * A).map (Int.castRingHom K)).mulVec c = 0 := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hAc, Matrix.mulVec_zero]
  have hdetK : ((B * A).map (Int.castRingHom K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetK hM)

/-- **Transfer principle.** If the reductions modulo a prime `p` of a family of integer power
series are linearly independent over `𝔽ₚ`, then the images of the family are linearly
independent over every domain of characteristic zero. -/
theorem linearIndependent_map_of_zmod (v : ι → ℤ⟦X⟧)
    (h : LinearIndependent (ZMod p) fun i ↦ map (Int.castRingHom (ZMod p)) (v i)) :
    LinearIndependent K fun i ↦ map (Int.castRingHom K) (v i) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  exact fun s ↦ linearIndependent_map_of_zmod_of_finite p K (fun i : s ↦ v i)
    (h.comp _ Subtype.val_injective)

end Transfer

section Polynomial

/-- An element is transcendental exactly when its powers are linearly independent. -/
theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (x : A) : Transcendental R x ↔ LinearIndependent R fun j : ℕ ↦ x ^ j := by
  classical
  constructor
  · intro hx
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h0 := transcendental_iff.mp hx (∑ j ∈ s, Polynomial.monomial j (g j))
      (by simpa [map_sum, Polynomial.aeval_monomial, Algebra.smul_def] using hg)
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, hi] using
      congrArg (fun q : R[X] ↦ q.coeff i) h0
  · intro hx
    rw [transcendental_iff]
    intro P hP
    rw [Polynomial.aeval_eq_sum_range] at hP
    ext i
    by_cases hi : i < P.natDegree + 1
    · exact linearIndependent_iff'.mp hx _ _ hP i (Finset.mem_range.mpr hi)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

variable {k : Type*}

theorem monomial_one_smul_powerSeries [CommRing k] (h : ℕ) (w : k⟦X⟧) :
    Polynomial.monomial h (1 : k) • w = X ^ h * w := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply']
  simp [Polynomial.coe_monomial, PowerSeries.X_pow_eq]

/-- Independence over `k[X]` of power series gives independence over `k` of their products with
the monomials. -/
theorem linearIndependent_X_pow_mul [Field k] {v : ι → k⟦X⟧} (h : LinearIndependent k[X] v) :
    LinearIndependent k fun q : ℕ × ι ↦ X ^ q.1 * v q.2 := by
  convert linearIndependent_smul (Polynomial.basisMonomials k).linearIndependent h using 1
  ext q
  simp [monomial_one_smul_powerSeries]

/-- Independence over `k` of the products with the monomials gives independence over `k[X]`. -/
theorem linearIndependent_of_X_pow_mul [CommRing k] {v : ι → k⟦X⟧}
    (h : LinearIndependent k fun q : ℕ × ι ↦ X ^ q.1 * v q.2) : LinearIndependent k[X] v := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  let D := s.sup (fun i ↦ (g i).natDegree) + 1
  have hdeg : ∀ j ∈ s, (g j).natDegree < D := fun j hj ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ (g i).natDegree) hj)
  have hsum : ∑ q ∈ Finset.range D ×ˢ s, (g q.2).coeff q.1 • (X ^ q.1 * v q.2) = 0 := by
    rw [Finset.sum_product_right, ← hg]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    conv_rhs => rw [Polynomial.as_sum_range' (g j) D (hdeg j hj), Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← monomial_one_smul_powerSeries, ← smul_assoc, Polynomial.smul_monomial, smul_eq_mul,
      mul_one]
  ext m
  by_cases hm : m < D
  · exact h _ _ hsum (m, i) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, hi⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg i hi; simp; omega)

theorem linearIndependent_X_pow_mul_iff [Field k] {v : ι → k⟦X⟧} :
    (LinearIndependent k fun q : ℕ × ι ↦ X ^ q.1 * v q.2) ↔ LinearIndependent k[X] v :=
  ⟨linearIndependent_of_X_pow_mul, linearIndependent_X_pow_mul⟩

instance instIsScalarTowerPolynomialPowerSeriesLaurentSeries [Field k] :
    IsScalarTower k[X] k⟦X⟧ k⸨X⸩ :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Power series are linearly independent over `k[X]` exactly when their Laurent series are
linearly independent over `k(X)`. -/
theorem linearIndependent_ratFunc_iff [Field k] {v : ι → k⟦X⟧} :
    (LinearIndependent (RatFunc k) fun i ↦ (v i : k⸨X⸩)) ↔ LinearIndependent k[X] v := by
  rw [← LinearIndependent.iff_fractionRing k[X] (RatFunc k)]
  let φ := (IsScalarTower.toAlgHom k[X] k⟦X⟧ k⸨X⸩).toLinearMap
  refine ⟨LinearIndependent.of_comp φ, fun h ↦ h.map' φ ?_⟩
  exact LinearMap.ker_eq_bot.mpr HahnSeries.ofPowerSeries_injective

end Polynomial

section Reduction

variable (p : ℕ) [Fact p.Prime]

/-- Independence modulo `p` over `𝔽ₚ[X]` transfers to independence over `K[X]` for every
characteristic-zero domain `K`. -/
theorem linearIndependent_polynomial_of_zmod (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    (v : ι → ℤ⟦X⟧)
    (h : LinearIndependent (ZMod p)[X] fun i ↦ map (Int.castRingHom (ZMod p)) (v i)) :
    LinearIndependent K[X] fun i ↦ map (Int.castRingHom K) (v i) := by
  refine linearIndependent_of_X_pow_mul ?_
  have := linearIndependent_map_of_zmod p K (fun q : ℕ × ι ↦ X ^ q.1 * v q.2)
    (by simpa using linearIndependent_X_pow_mul h)
  simpa using this

/-- **Transfer over rational function fields.** If the reductions modulo `p` of a family of
integer power series are linearly independent over `𝔽ₚ(X)`, then their images are linearly
independent over `K(X)` for every field `K` of characteristic zero. -/
theorem linearIndependent_ratFunc_of_zmod (K : Type*) [Field K] [CharZero K] (v : ι → ℤ⟦X⟧)
    (h : LinearIndependent (RatFunc (ZMod p))
      fun i ↦ ((map (Int.castRingHom (ZMod p)) (v i) : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    LinearIndependent (RatFunc K) fun i ↦ ((map (Int.castRingHom K) (v i) : K⟦X⟧) : K⸨X⸩) :=
  linearIndependent_ratFunc_iff.mpr <|
    linearIndependent_polynomial_of_zmod p K v (linearIndependent_ratFunc_iff.mp h)

/-- If the reduction of an integer power series modulo `p` is transcendental over `𝔽ₚ(X)`, then
its image in `K⟦X⟧` is transcendental over `K[X]` for every characteristic-zero domain `K`. -/
theorem transcendental_polynomial_of_zmod (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    (f : ℤ⟦X⟧)
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    Transcendental K[X] (map (Int.castRingHom K) f) := by
  rw [transcendental_iff_linearIndependent_pow] at h ⊢
  have hp : LinearIndependent (ZMod p)[X] fun j : ℕ ↦ map (Int.castRingHom (ZMod p)) (f ^ j) :=
    linearIndependent_ratFunc_iff.mp (by simpa using h)
  simpa using linearIndependent_polynomial_of_zmod p K (fun j : ℕ ↦ f ^ j) hp

/-- **Transcendence in characteristic zero.** If the reduction of an integer power series modulo
`p` is transcendental over `𝔽ₚ(X)`, then its image in `K⸨X⸩` is transcendental over `K(X)` for
every field `K` of characteristic zero. -/
theorem transcendental_ratFunc_of_zmod (K : Type*) [Field K] [CharZero K] (f : ℤ⟦X⟧)
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    Transcendental (RatFunc K) ((map (Int.castRingHom K) f : K⟦X⟧) : K⸨X⸩) := by
  rw [transcendental_iff_linearIndependent_pow] at h ⊢
  simpa using linearIndependent_ratFunc_of_zmod p K (fun j : ℕ ↦ f ^ j) (by simpa using h)

/-- **Frobenius for power series over `𝔽ₚ`.** Substituting `X ^ (p ^ e)` for `X` is the same as
raising to the power `p ^ e`. -/
theorem expand_prime_pow_eq_pow (g : (ZMod p)⟦X⟧) (e : ℕ) :
    expand (p ^ e) (pow_ne_zero e (Fact.out : p.Prime).ne_zero) g = g ^ p ^ e := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hfrob : iterateFrobenius (ZMod p) p e = RingHom.id _ := by
    ext a
    simp [iterateFrobenius_def, ZMod.pow_card_pow]
  ext n
  have key : trunc (n + 1) g ^ p ^ e = Polynomial.expand (ZMod p) (p ^ e) (trunc (n + 1) g) := by
    rw [← Polynomial.map_iterateFrobenius_expand p, hfrob, Polynomial.map_id]
  have htr := congrArg (fun q : (ZMod p)[X] ↦ q.coeff n) (trunc_trunc_pow g (n + 1) (p ^ e))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at htr
  rw [← htr, ← Polynomial.coe_pow, key, Polynomial.coeff_coe, Polynomial.coeff_expand hq,
    coeff_expand, coeff_trunc]
  split_ifs with h1 h2 <;> try rfl
  exact absurd (Nat.lt_succ_of_le (Nat.div_le_self n _)) h2

/-- **Dilations by powers of `p`.** If the reduction of an integer power series `f` modulo `p` is
transcendental over `𝔽ₚ(X)`, then for every field `K` of characteristic zero the Laurent series
`1` and `f(X ^ (p ^ e))`, `e ∈ ℕ`, are linearly independent over `K(X)`. The index `none` stands
for the constant series `1`. -/
theorem linearIndependent_expand_of_zmod (K : Type*) [Field K] [CharZero K] (f : ℤ⟦X⟧)
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    LinearIndependent (RatFunc K) fun o : Option ℕ ↦
      o.elim 1 fun e ↦ ((expand (p ^ e) (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
        (map (Int.castRingHom K) f) : K⟦X⟧) : K⸨X⸩) := by
  have hp : p.Prime := Fact.out
  let v : Option ℕ → ℤ⟦X⟧ := fun o ↦ o.elim 1 fun e ↦ expand (p ^ e) (pow_ne_zero e hp.ne_zero) f
  let idx : Option ℕ → ℕ := fun o ↦ o.elim 0 fun e ↦ p ^ e
  have hidx : Function.Injective idx := by
    rintro (_ | a) (_ | b) hab <;> simp only [idx, Option.elim] at hab
    · rfl
    · exact absurd hab.symm (pow_ne_zero b hp.ne_zero)
    · exact absurd hab (pow_ne_zero a hp.ne_zero)
    · rw [Nat.pow_right_injective hp.two_le hab]
  rw [transcendental_iff_linearIndependent_pow] at h
  have heq : (fun o ↦ ((map (Int.castRingHom (ZMod p)) (v o) : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) =
      (fun j : ℕ ↦ ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ^ j) ∘
        idx := by
    ext1 o
    cases o <;> simp [v, idx, expand_prime_pow_eq_pow]
  convert linearIndependent_ratFunc_of_zmod p K v (heq ▸ h.comp idx hidx) using 1
  ext1 o
  cases o <;> simp [v]

/-- **No linear Mahler relation in a prime-power base.** Let the reduction of an integer power
series `f` modulo `p` be transcendental over `𝔽ₚ(X)`, let `K` be a field of characteristic zero
and let `s ≥ 1`. If rational functions `P 0, …, P r` and `R` over `K` satisfy
`∑ⱼ P j · f(X ^ ((p ^ s) ^ j)) = R`, then all of them vanish. -/
theorem eq_zero_of_mahler_of_zmod (K : Type*) [Field K] [CharZero K] (f : ℤ⟦X⟧)
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩))
    {s : ℕ} (hs : s ≠ 0) {r : ℕ} (P : Fin (r + 1) → RatFunc K) (R : RatFunc K)
    (hrel : ∑ j, (P j : K⸨X⸩) * ((expand ((p ^ s) ^ (j : ℕ))
      (pow_ne_zero _ (pow_ne_zero s (Fact.out : p.Prime).ne_zero))
      (map (Int.castRingHom K) f) : K⟦X⟧) : K⸨X⸩) = R) :
    (∀ j, P j = 0) ∧ R = 0 := by
  let w : Option (Fin (r + 1)) → Option ℕ := Option.map fun j ↦ s * j
  have hw : Function.Injective w :=
    Option.map_injective ((mul_right_injective₀ hs).comp Fin.val_injective)
  have hli := Fintype.linearIndependent_iff.mp
    ((linearIndependent_expand_of_zmod p K f h).comp w hw) (fun o ↦ o.elim (-R) P) (by
      rw [Fintype.sum_option]
      simp only [Function.comp_apply, w, Option.map_none, Option.map_some, Option.elim,
        Algebra.smul_def, pow_mul]
      rw [mul_one, hrel, map_neg, neg_add_cancel])
  exact ⟨fun j ↦ hli (some j), neg_eq_zero.mp (hli none)⟩

end Reduction

section MixedPowers

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] (f : ℤ⟦X⟧)

/-- Monomials in prime-power dilations are independent when their exponents after Frobenius
substitution are all distinct. -/
theorem linearIndependent_dilation_monomials_of_zmod {ι J : Type*} [Fintype J]
    (e : J → ℕ) (a : ι → J → ℕ)
    (hinj : Function.Injective (fun i ↦ ∑ j, p ^ (e j) * a i j))
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    LinearIndependent (RatFunc K) fun i ↦ ∏ j,
      (((expand (p ^ (e j)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        (map (Int.castRingHom K) f) : K⟦X⟧) : K⸨X⸩) ^ a i j) := by
  let v (i : ι) := ∏ j, (expand (p ^ (e j)) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) f) ^ a i j
  rw [transcendental_iff_linearIndependent_pow] at h
  have hh := h.comp _ hinj
  have hred : LinearIndependent (RatFunc (ZMod p)) fun i ↦
      ((map (Int.castRingHom (ZMod p)) (v i) : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) := by
    have heq : (fun i ↦
        ((map (Int.castRingHom (ZMod p)) (v i) : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) =
        (fun n : ℕ ↦ ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) ^ n) ∘
          (fun i ↦ ∑ j, p ^ (e j) * a i j) := by
      ext1 i
      simp [v, Function.comp_apply, expand_prime_pow_eq_pow, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [heq]
    exact hh
  simpa [v] using linearIndependent_ratFunc_of_zmod p K v hred
/-- For the pair of dilations at exponents one and `p ^ e`, the first degree may range below
`p ^ e` and the second degree is unrestricted. -/
theorem linearIndependent_mixed_powers_of_zmod (e : ℕ)
    (h : Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) f : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)) :
    LinearIndependent (RatFunc K) fun ij : Fin (p ^ e) × ℕ ↦
      (((map (Int.castRingHom K) f : K⟦X⟧) : K⸨X⸩) ^ (ij.1 : ℕ)) *
      (((expand (p ^ e) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        (map (Int.castRingHom K) f) : K⟦X⟧) : K⸨X⸩) ^ ij.2) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp
  let idx (ij : Fin (p ^ e) × ℕ) := (ij.1 : ℕ) + p ^ e * ij.2
  have hi : Function.Injective idx := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    change (i : ℕ) + p ^ e * j = (i' : ℕ) + p ^ e * j' at he
    have he' := congrArg (fun a ↦ a % p ^ e) he
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at he'
    obtain rfl : i = i' := Fin.ext he'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpe) (Nat.add_left_cancel he))
  let E : Bool → ℕ := fun t ↦ if t then e else 0
  let A (ij : Fin (p ^ e) × ℕ) (t : Bool) := if t then ij.2 else (ij.1 : ℕ)
  have hidx : Function.Injective (fun ij ↦ ∑ t, p ^ E t * A ij t) := by
    simpa [Fintype.sum_bool, E, A, idx, Nat.add_comm] using hi
  simpa [Fintype.prod_bool, E, A, mul_comm] using
    linearIndependent_dilation_monomials_of_zmod p K f E A hidx h

end MixedPowers

end RokickiConstant
