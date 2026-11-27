/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.DirichletCharacter.Basic
import RokickiConstant.General.ResidueRuns

/-! # Values of Dirichlet characters along the primes at an inverse integer base

Fix a modulus `q ≥ 1`, a base `b ≥ 2`, and let `r₀ < r₁ < ⋯` be the primes coprime to `q`. For a
Dirichlet character `χ` modulo `q` consider the complex number
`Z χ = ∑ₙ χ(rₙ) / b ^ (n + 1)`.

Let `K ⊆ ℂ` be a subfield whose elements all have the form `x + y θ` for rational `x, y` and one
fixed nonreal `θ`. The fields `ℚ`, `ℚ(i)` and `ℚ(√-3)` satisfy this hypothesis.
Under Shiu's theorem the values `Z χ` of distinct `K`-valued Dirichlet characters are linearly
independent over `K`. The principal character gives `1 / (b - 1)`, so every other value lies
outside `K`. More generally `∑ₙ w(rₙ) / b ^ (n + 1)` lies in `K`, for `K`-valued weights `w` on the
units, exactly when `w` is constant.

## The argument

Under the prime-run hypothesis, the real unit-class constants `xᵤ = ∑ₙ [rₙ ≡ u] / b ^ (n + 1)` are linearly independent over `ℚ`:
the only rational relations among `1` and the `xᵤ` are multiples of `∑ᵤ xᵤ = 1 / (b - 1)`
(`RokickiConstant.ShiuHypothesis.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff`), and such a
relation without constant term is zero. Writing the coefficients of a `K`-linear relation as
`sᵤ + tᵤ θ` with `sᵤ, tᵤ` rational, the imaginary part of the relation is `θ.im ∑ tᵤ xᵤ = 0`, and
then its real part is `∑ sᵤ xᵤ = 0`, because the `xᵤ` are real. Both rational relations are
trivial. Hence the `xᵤ` are independent over `K`, and `w ↦ ∑ᵤ w u xᵤ` is an injective `K`-linear
map on the `K`-valued functions on the unit group. Dedekind's theorem
(`linearIndependent_monoidHom`) makes distinct monoid homomorphisms `(ZMod q)ˣ →* K` independent
in that space, and `Z χ` is the image of the restriction of `χ` to the units.

The argument uses that the `xᵤ` are real and that `K` is contained in the rational span of
`1, θ` for a nonreal `θ`.
It does not reach real fields other than `ℚ`, nor fields of degree larger than two.

## Main definitions

* `RokickiConstant.quadraticSubfield θ p r hθ him`: the subfield `ℚ + ℚθ` of `ℂ` for a nonreal
  root `θ` of `X ^ 2 - p X - r`. It equals `Subfield.closure {θ}`.
* `RokickiConstant.unitsMonoidHom χ`: the restriction of a Dirichlet character to the units.

## Main results

* `LinearIndependent.complex_ofReal`: `ℚ`-independent real numbers stay independent over every
  subfield `ℚ + ℚθ` of `ℂ` with `θ` not real.
* `RokickiConstant.ShiuHypothesis.linearIndependent_rat_unitClassConstant`: under Shiu's
  theorem, the full family of unit-class constants is independent over `ℚ`.
* `RokickiConstant.ShiuHypothesis.linearIndependent_tsum_dirichletCharacter`: the values of the
  `K`-valued Dirichlet characters are independent over `K`.
* `RokickiConstant.tsum_one_dirichletCharacter`: the principal character gives `1 / (b - 1)`.
* `RokickiConstant.ShiuHypothesis.exists_tsum_eq_coe_iff`: weighted values lie in `K` exactly for
  constant weights.
* `RokickiConstant.ShiuHypothesis.not_exists_tsum_dirichletCharacter_eq_coe`: the value of a
  nonprincipal character lies outside `K`.
* `RokickiConstant.ShiuHypothesis.linearIndependent_tsum_dirichletCharacter_gaussian` and
  `RokickiConstant.ShiuHypothesis.linearIndependent_tsum_dirichletCharacter_sqrt_neg_three`: the
  instances `K = ℚ(i)` and `K = ℚ(√-3)`.
-/

open Complex Finset

/-- **Rational independence over a quadratic subfield.** If the real numbers `v i` are linearly
independent over `ℚ` and `K ⊆ ℂ` consists of numbers `x + y θ` with `x, y` rational and `θ` not
real, then the `v i` are linearly independent over `K` in `ℂ`. -/
theorem LinearIndependent.complex_ofReal {ι : Type*} {v : ι → ℝ} (hv : LinearIndependent ℚ v)
    (K : Subfield ℂ) {θ : ℂ} (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) :
    LinearIndependent K fun i ↦ (v i : ℂ) := by
  have hK' (z : K) : ∃ x y : ℚ, (z : ℂ) = x + y * θ := hK z z.2
  choose x y hxy using hK'
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  have hsplit : ∑ j ∈ s, g j • (v j : ℂ) =
      ((∑ j ∈ s, (x (g j) : ℝ) * v j : ℝ) : ℂ) + ((∑ j ∈ s, (y (g j) : ℝ) * v j : ℝ) : ℂ) * θ := by
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    change (g j : ℂ) * v j = _
    rw [hxy (g j)]
    ring
  rw [hsplit] at hg
  have him := congrArg Complex.im hg
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, zero_mul, add_zero, zero_im] at him
  have hy : ∑ j ∈ s, (y (g j) : ℝ) * v j = 0 := (mul_eq_zero.1 him).resolve_right hθ
  rw [hy, ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at hg
  have hx0 := hv s (fun j ↦ x (g j)) (by simpa [Rat.smul_def] using hg) i hi
  have hy0 := hv s (fun j ↦ y (g j)) (by simpa [Rat.smul_def] using hy) i hi
  refine Subtype.ext ?_
  rw [hxy (g i), hx0, hy0]
  simp

namespace RokickiConstant

section QuadraticSubfield

variable (θ : ℂ) (p r : ℚ) (hθ : θ ^ 2 = p * θ + r) (him : θ.im ≠ 0)

/-- The subfield `ℚ + ℚθ` of `ℂ`, for a nonreal root `θ` of `X ^ 2 - p X - r` with `p` and `r`
rational. -/
def quadraticSubfield : Subfield ℂ where
  carrier := {z | ∃ x y : ℚ, z = x + y * θ}
  mul_mem' := by
    rintro _ _ ⟨a, c, rfl⟩ ⟨d, e, rfl⟩
    exact ⟨a * d + c * e * r, a * e + c * d + c * e * p, by
      push_cast
      linear_combination (c * e : ℂ) * hθ⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, c, rfl⟩ ⟨d, e, rfl⟩
    exact ⟨a + d, c + e, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, c, rfl⟩
    exact ⟨-a, -c, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨a, c, rfl⟩
    by_cases hz : (a + c * θ : ℂ) = 0
    · exact ⟨0, 0, by simp [hz]⟩
    have hw : (a + c * p - c * θ : ℂ) ≠ 0 := by
      intro h0
      obtain rfl : c = 0 := by simpa [him] using congrArg Complex.im h0
      simp only [Rat.cast_zero, zero_mul, add_zero, sub_zero] at h0
      exact hz (by simp [h0])
    have hN : (a + c * θ : ℂ) * (a + c * p - c * θ) =
        ((a ^ 2 + a * c * p - c ^ 2 * r : ℚ) : ℂ) := by
      push_cast
      linear_combination (-(c : ℂ) ^ 2) * hθ
    have hN0 : ((a ^ 2 + a * c * p - c ^ 2 * r : ℚ) : ℂ) ≠ 0 := hN ▸ mul_ne_zero hz hw
    refine ⟨(a + c * p) / (a ^ 2 + a * c * p - c ^ 2 * r),
      -c / (a ^ 2 + a * c * p - c ^ 2 * r), ?_⟩
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [Rat.cast_div, Rat.cast_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div,
      div_eq_one_iff_eq hN0, ← hN]
    push_cast
    ring

variable {θ p r}

theorem mem_quadraticSubfield {z : ℂ} :
    z ∈ quadraticSubfield θ p r hθ him ↔ ∃ x y : ℚ, z = x + y * θ :=
  Iff.rfl

/-- `ℚ + ℚθ` is the subfield of `ℂ` generated by `θ`. -/
theorem quadraticSubfield_eq_closure :
    quadraticSubfield θ p r hθ him = Subfield.closure {θ} := by
  refine le_antisymm (fun z hz ↦ ?_) ((Subfield.closure_le).2 ?_)
  · obtain ⟨x, y, rfl⟩ := hz
    have hθ' : θ ∈ Subfield.closure {θ} := Subfield.subset_closure rfl
    exact add_mem (SubfieldClass.ratCast_mem _ x)
      (mul_mem (SubfieldClass.ratCast_mem _ y) hθ')
  · rintro _ rfl
    exact ⟨0, 1, by simp⟩

include hθ him in
/-- Every element of the subfield of `ℂ` generated by a nonreal root `θ` of `X ^ 2 - p X - r` is
`x + y θ` with `x, y` rational. -/
theorem exists_eq_add_mul_of_mem_closure {z : ℂ} (hz : z ∈ Subfield.closure {θ}) :
    ∃ x y : ℚ, z = x + y * θ :=
  (mem_quadraticSubfield hθ him).1 (quadraticSubfield_eq_closure hθ him ▸ hz)

end QuadraticSubfield

section UnitsMonoidHom

/-- The restriction of a Dirichlet character to the units modulo `q`, as a monoid homomorphism
to the values. -/
noncomputable def unitsMonoidHom {q : ℕ} {R : Type*} [CommMonoidWithZero R]
    (χ : DirichletCharacter R q) : (ZMod q)ˣ →* R :=
  (Units.coeHom R).comp χ.toUnitHom

@[simp]
theorem unitsMonoidHom_apply {q : ℕ} {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R q)
    (u : (ZMod q)ˣ) : unitsMonoidHom χ u = χ u :=
  MulChar.coe_toUnitHom χ u

/-- Distinct Dirichlet characters have distinct restrictions to the units. -/
theorem unitsMonoidHom_injective {q : ℕ} {R : Type*} [CommMonoidWithZero R] :
    Function.Injective (unitsMonoidHom (R := R) (q := q)) := fun χ χ' h ↦
  MulChar.ext fun u ↦ by rw [← unitsMonoidHom_apply, h, unitsMonoidHom_apply]

end UnitsMonoidHom

variable {q : ℕ} [NeZero q] {b : ℕ}

/-- Every complex weight function on the units gives the corresponding combination of the real
unit-class constants: `∑ₙ w(rₙ) / b ^ (n + 1) = ∑ᵤ w u xᵤ`. -/
theorem tsum_comp_coprimePrimeUnit_div_pow (hb : 2 ≤ b) (w : (ZMod q)ˣ → ℂ) :
    ∑' n : ℕ, w (coprimePrimeUnit q n) / b ^ (n + 1) =
      ∑ u, w u * (Real.unitClassConstant q b u : ℂ) := by
  simp only [Real.unitClassConstant, Real.weightedResidueConstant, ofReal_tsum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun u _ ↦ (Complex.summable_ofReal.2
    (summable_comp_div_pow hb (coprimePrimeUnit q)
      (fun v ↦ ((if v = u then 1 else 0 : ℚ) : ℝ)))).mul_left _]
  refine tsum_congr fun n ↦ ?_
  rw [sum_eq_single (coprimePrimeUnit q n) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp [div_eq_mul_inv]

/-- **The principal character** gives `∑ₙ 1 / b ^ (n + 1) = 1 / (b - 1)`. -/
theorem tsum_one_dirichletCharacter (hb : 2 ≤ b) (K : Subfield ℂ) :
    ∑' n : ℕ, (((1 : DirichletCharacter K q) (coprimePrime q n) : K) : ℂ) / b ^ (n + 1) =
      1 / (b - 1) := by
  have h := tsum_comp_coprimePrimeUnit_div_pow (q := q) hb fun _ ↦ 1
  simp only [one_mul] at h
  rw [← ofReal_sum, Real.sum_unitClassConstant hb] at h
  have h1 (n : ℕ) : (((1 : DirichletCharacter K q) (coprimePrime q n) : K) : ℂ) = 1 := by
    rw [← coe_coprimePrimeUnit, MulChar.one_apply_coe]
    rfl
  simp only [h1, h]
  push_cast
  rfl

namespace ShiuHypothesis

/-- **The full family of unit-class constants is independent over `ℚ`**, under Shiu's theorem. -/
theorem linearIndependent_rat_unitClassConstant (h : ShiuHypothesis q) (hb : 2 ≤ b) :
    LinearIndependent ℚ (Real.unitClassConstant q b) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨t, ht, h0⟩ := (h.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff hb 0 g).1
    (by simpa [Rat.smul_def] using hg)
  have hb' : (b : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  have ht0 : t = 0 := by
    rw [eq_comm, neg_div, neg_eq_zero, div_eq_zero_iff] at h0
    exact h0.resolve_right hb'
  exact fun u ↦ (ht u).trans ht0

variable (K : Subfield ℂ) {θ : ℂ}

/-- Under Shiu's theorem the unit-class constants are linearly independent over every subfield
`K = ℚ + ℚθ` of `ℂ` with `θ` not real. -/
theorem linearIndependent_ofReal_unitClassConstant (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) :
    LinearIndependent K fun u ↦ (Real.unitClassConstant q b u : ℂ) :=
  (h.linearIndependent_rat_unitClassConstant hb).complex_ofReal K hθ hK

/-- **Values of monoid homomorphisms on the units.** Under Shiu's theorem, for every subfield
`K = ℚ + ℚθ` of `ℂ` with `θ` not real, the numbers `∑ₙ χ(rₙ) / b ^ (n + 1)` for the distinct
homomorphisms `χ : (ZMod q)ˣ →* K` are linearly independent over `K`. -/
theorem linearIndependent_tsum_monoidHom (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) :
    LinearIndependent K fun χ : (ZMod q)ˣ →* K ↦
      ∑' n : ℕ, (χ (coprimePrimeUnit q n) : ℂ) / b ^ (n + 1) := by
  have hL := h.linearIndependent_ofReal_unitClassConstant K hb hθ hK
  have hker : LinearMap.ker (Fintype.linearCombination K
      fun u ↦ (Real.unitClassConstant q b u : ℂ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hL)
  have e : (fun χ : (ZMod q)ˣ →* K ↦ ∑' n : ℕ, (χ (coprimePrimeUnit q n) : ℂ) / b ^ (n + 1)) =
      Fintype.linearCombination K (fun u ↦ (Real.unitClassConstant q b u : ℂ)) ∘
        fun χ : (ZMod q)ˣ →* K ↦ (χ : (ZMod q)ˣ → K) := by
    funext χ
    rw [Function.comp_apply, Fintype.linearCombination_apply,
      tsum_comp_coprimePrimeUnit_div_pow hb fun u ↦ (χ u : ℂ)]
    rfl
  rw [e]
  exact (linearIndependent_monoidHom (ZMod q)ˣ K).map' _ hker

/-- **Values of Dirichlet characters along the primes are independent.** Under Shiu's theorem,
for every subfield `K = ℚ + ℚθ` of `ℂ` with `θ` not real, the numbers
`Z χ = ∑ₙ χ(rₙ) / b ^ (n + 1)` for the distinct `K`-valued Dirichlet characters `χ` modulo `q`
are linearly independent over `K`. Here `r₀ < r₁ < ⋯` are the primes coprime to `q`. -/
theorem linearIndependent_tsum_dirichletCharacter (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) :
    LinearIndependent K fun χ : DirichletCharacter K q ↦
      ∑' n : ℕ, ((χ (coprimePrime q n) : K) : ℂ) / b ^ (n + 1) := by
  convert (h.linearIndependent_tsum_monoidHom K hb hθ hK).comp _ unitsMonoidHom_injective using 1
  funext χ
  simp only [Function.comp_apply, unitsMonoidHom_apply, coe_coprimePrimeUnit]

/-- **Weighted values in `K`.** Under Shiu's theorem, for every subfield `K = ℚ + ℚθ` of `ℂ` with
`θ` not real and all `K`-valued weights `w` on the units modulo `q`, the number
`∑ₙ w(rₙ) / b ^ (n + 1)` lies in `K` if and only if `w` is constant. -/
theorem exists_tsum_eq_coe_iff (h : ShiuHypothesis q) (hb : 2 ≤ b) (hθ : θ.im ≠ 0)
    (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) (w : (ZMod q)ˣ → K) :
    (∃ z : K, ∑' n : ℕ, (w (coprimePrimeUnit q n) : ℂ) / b ^ (n + 1) = z) ↔
      ∀ u v, w u = w v := by
  have hb' : (b : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : b ≠ 1)
  have hsum : ∑ u : (ZMod q)ˣ, (Real.unitClassConstant q b u : ℂ) = 1 / (b - 1) := by
    rw [← ofReal_sum, Real.sum_unitClassConstant hb]
    push_cast
    rfl
  rw [tsum_comp_coprimePrimeUnit_div_pow hb fun u ↦ (w u : ℂ)]
  constructor
  · rintro ⟨z, hz⟩
    have hc : ∀ u, w u - z * (b - 1) = 0 :=
      Fintype.linearIndependent_iff.1 (h.linearIndependent_ofReal_unitClassConstant K hb hθ hK)
        _ (by
          change ∑ u, ((w u - z * (b - 1) : K) : ℂ) * _ = 0
          push_cast
          simp only [sub_mul, sum_sub_distrib, hz, ← mul_sum, hsum]
          field_simp
          ring)
    exact fun u v ↦ (sub_eq_zero.1 (hc u)).trans (sub_eq_zero.1 (hc v)).symm
  · intro hw
    refine ⟨w 1 / (b - 1), ?_⟩
    simp only [fun u ↦ hw u 1, ← mul_sum, hsum]
    push_cast
    ring

/-- **Nonprincipal values lie outside `K`.** Under Shiu's theorem, for every subfield
`K = ℚ + ℚθ` of `ℂ` with `θ` not real and every nonprincipal `K`-valued Dirichlet character `χ`
modulo `q`, the number `∑ₙ χ(rₙ) / b ^ (n + 1)` does not lie in `K`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe (h : ShiuHypothesis q) (hb : 2 ≤ b)
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) {χ : DirichletCharacter K q}
    (hχ : χ ≠ 1) :
    ¬ ∃ z : K, ∑' n : ℕ, ((χ (coprimePrime q n) : K) : ℂ) / b ^ (n + 1) = z := by
  intro hz
  have hc := (h.exists_tsum_eq_coe_iff K hb hθ hK fun u ↦ χ u).1 (by simpa using hz)
  refine hχ (MulChar.ext fun u ↦ ?_)
  rw [hc u 1, Units.val_one, MulChar.map_one, MulChar.one_apply_coe]

end ShiuHypothesis

/-! ### The fields `ℚ(i)` and `ℚ(√-3)` -/

/-- Every element of `ℚ(i) = Subfield.closure {I}` is `x + y i` with `x, y` rational. -/
theorem exists_eq_add_mul_I_of_mem_closure {z : ℂ} (hz : z ∈ Subfield.closure {I}) :
    ∃ x y : ℚ, z = x + y * I :=
  exists_eq_add_mul_of_mem_closure (p := 0) (r := -1) (by simp) (by simp) hz

/-- `(√3 : ℂ) * I` is a square root of `-3`. -/
theorem sqrt_three_mul_I_sq : ((√3 : ℂ) * I) ^ 2 = -3 := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

/-- Every element of `ℚ(√-3) = Subfield.closure {√3 i}` is `x + y √3 i` with `x, y` rational. -/
theorem exists_eq_add_mul_sqrt_three_mul_I_of_mem_closure {z : ℂ}
    (hz : z ∈ Subfield.closure {(√3 : ℂ) * I}) : ∃ x y : ℚ, z = x + y * ((√3 : ℂ) * I) :=
  exists_eq_add_mul_of_mem_closure (p := 0) (r := -3) (by simp [sqrt_three_mul_I_sq])
    (by simp) hz

namespace ShiuHypothesis

/-- **Gaussian characters.** Under Shiu's theorem the values `∑ₙ χ(rₙ) / b ^ (n + 1)` of the
distinct Dirichlet characters modulo `q` with values in `ℚ(i)` are linearly independent over
`ℚ(i)`. Every quartic character, read with values in `ℚ(i)`, is one of them. -/
theorem linearIndependent_tsum_dirichletCharacter_gaussian (h : ShiuHypothesis q) (hb : 2 ≤ b) :
    LinearIndependent (Subfield.closure {I}) fun χ : DirichletCharacter (Subfield.closure {I}) q ↦
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {I}) : ℂ) / b ^ (n + 1) :=
  h.linearIndependent_tsum_dirichletCharacter _ hb (θ := I) (by simp)
    fun _ ↦ exists_eq_add_mul_I_of_mem_closure

/-- Under Shiu's theorem, the value `∑ₙ χ(rₙ) / b ^ (n + 1)` of a nonprincipal Dirichlet
character modulo `q` with values in `ℚ(i)` does not lie in `ℚ(i)`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe_gaussian (h : ShiuHypothesis q) (hb : 2 ≤ b)
    {χ : DirichletCharacter (Subfield.closure {I}) q} (hχ : χ ≠ 1) :
    ¬ ∃ z : Subfield.closure {I},
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {I}) : ℂ) / b ^ (n + 1) = z :=
  h.not_exists_tsum_dirichletCharacter_eq_coe _ hb (θ := I) (by simp)
    (fun _ ↦ exists_eq_add_mul_I_of_mem_closure) hχ

/-- **Eisenstein characters.** Under Shiu's theorem the values `∑ₙ χ(rₙ) / b ^ (n + 1)` of the
distinct Dirichlet characters modulo `q` with values in `ℚ(√-3)` are linearly independent over
`ℚ(√-3)`. Every cubic and every sextic character, read with values in `ℚ(√-3)`, is one of them.
-/
theorem linearIndependent_tsum_dirichletCharacter_sqrt_neg_three (h : ShiuHypothesis q)
    (hb : 2 ≤ b) :
    LinearIndependent (Subfield.closure {(√3 : ℂ) * I})
      fun χ : DirichletCharacter (Subfield.closure {(√3 : ℂ) * I}) q ↦
        ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {(√3 : ℂ) * I}) : ℂ) / b ^ (n + 1) :=
  h.linearIndependent_tsum_dirichletCharacter _ hb (θ := (√3 : ℂ) * I) (by simp)
    fun _ ↦ exists_eq_add_mul_sqrt_three_mul_I_of_mem_closure

/-- Under Shiu's theorem, the value `∑ₙ χ(rₙ) / b ^ (n + 1)` of a nonprincipal Dirichlet
character modulo `q` with values in `ℚ(√-3)` does not lie in `ℚ(√-3)`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe_sqrt_neg_three (h : ShiuHypothesis q)
    (hb : 2 ≤ b) {χ : DirichletCharacter (Subfield.closure {(√3 : ℂ) * I}) q} (hχ : χ ≠ 1) :
    ¬ ∃ z : Subfield.closure {(√3 : ℂ) * I},
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {(√3 : ℂ) * I}) : ℂ) / b ^ (n + 1) =
        z :=
  h.not_exists_tsum_dirichletCharacter_eq_coe _ hb (θ := (√3 : ℂ) * I) (by simp)
    (fun _ ↦ exists_eq_add_mul_sqrt_three_mul_I_of_mem_closure) hχ

end ShiuHypothesis

end RokickiConstant
