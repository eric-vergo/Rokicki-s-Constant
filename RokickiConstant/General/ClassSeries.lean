/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.RingTheory.PowerSeries.WellKnown
import RokickiConstant.General.ReductionModP
import RokickiConstant.General.ResidueRuns

/-! # Residue-class series are linearly independent over rational functions

Let `K` be any field and `u : ℕ → α` a sequence. The class series of a symbol `a` is the
indicator series `Fₐ = ∑ₙ [u n = a] X ^ (n + 1)` in `K⟦X⟧`. If every symbol of a family has runs
of every length in `u`, then the family of its class series is linearly independent over `K(X)`.
No hypothesis on the characteristic of `K` is needed, even when it divides the number of symbols.

## The argument

Let `∑ₐ Pₐ Fₐ = 0` with polynomial coefficients of degree at most `D`. Inside a run
`u N = ⋯ = u (N + D) = a`, the coefficient of `X ^ (N + D + 1)` in the relation is `Pₐ(1)`
(`RokickiConstant.coeff_sum_smul_classSeries_of_run`), so every `Pₐ` vanishes at `1`. Dividing all
coefficients by `X - 1` gives a new relation, since `K⟦X⟧` is a domain. Hence every power of
`X - 1` divides every `Pₐ`, and the coefficients are zero.

For a finite alphabet, `(1 - X) ∑ₐ Fₐ = X`. More generally, if `p · 1 = q · ∑ₐ wₐ` for nonzero
polynomials `p` and `q` and a family `w` independent over `K[X]`, then replacing one `wₐ` by `1`
keeps the family independent (`RokickiConstant.linearIndependent_option_of_smul_one_eq_smul_sum`).

## Main definitions

* `RokickiConstant.classSeries K u a`: the class series `∑ₙ [u n = a] X ^ (n + 1)` in `K⟦X⟧`.

## Main results

* `RokickiConstant.coeff_sum_smul_classSeries_of_run`: inside a run of `a` of length `D + 1`,
  the coefficient of `∑ Pᵢ Fᵢ` at `N + D + 1` is the sum of the `Pᵢ(1)` over the classes `a`.
* `RokickiConstant.linearIndependent_classSeries_ratFunc`: class series of symbols with runs of
  every length are linearly independent over `K(X)`.
* `RokickiConstant.linearIndependent_option_classSeries_ratFunc`: on a finite alphabet where every
  symbol has runs of every length, `1` and the class series of all symbols but one are linearly
  independent over `K(X)`.
* `RokickiConstant.ShiuHypothesis.linearIndependent_classSeries_ratFunc` and
  `RokickiConstant.ShiuHypothesis.linearIndependent_option_classSeries_ratFunc`: the same for the
  residues modulo `q` of the consecutive primes coprime to `q`, under Shiu's theorem.
* `RokickiConstant.ShiuHypothesis.linearIndependent_classSeries_nthPrime_ratFunc`: under Shiu's
  theorem, the unit-class series modulo `q` of the sequence of all primes `2, 3, 5, …` are
  linearly independent over `K(X)`.
* `RokickiConstant.ShiuHypothesis.linearIndependent_one_classSeries_four_ratFunc` and
  `RokickiConstant.ShiuHypothesis.polynomial_mul_classSeries_four_ne`: under Shiu's theorem for
  `q = 4`, the digit series `∑ₖ bₖ X ^ (k + 1)` of Rokicki's constant is not a rational function
  over any field.
-/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant

variable (K : Type*) [Field K] {α : Type*} [DecidableEq α]

/-- The class series `∑ₙ [u n = a] X ^ (n + 1)` of the symbol `a` in the sequence `u`. -/
noncomputable def classSeries (u : ℕ → α) (a : α) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ match n with
  | 0 => 0
  | k + 1 => if u k = a then 1 else 0

variable {K}

@[simp]
theorem coeff_zero_classSeries (u : ℕ → α) (a : α) : coeff 0 (classSeries K u a) = 0 := by
  simp [classSeries]

@[simp]
theorem coeff_succ_classSeries (u : ℕ → α) (a : α) (n : ℕ) :
    coeff (n + 1) (classSeries K u a) = if u n = a then 1 else 0 := by
  simp [classSeries]

/-- Inside a run `u N = ⋯ = u (N + D) = a`, the coefficient of `X ^ (N + D + 1)` in `P Fc` is
`P(1)` if `c = a` and `0` otherwise, for every polynomial `P` of degree at most `D`. -/
theorem coeff_smul_classSeries_of_run {u : ℕ → α} {a c : α} {P : K[X]} {N D : ℕ}
    (hD : P.natDegree ≤ D) (h : ∀ i ≤ D, u (N + i) = a) :
    coeff (N + D + 1) (P • classSeries K u c) = if a = c then P.eval 1 else 0 := by
  have hs : P • classSeries K u c = (P : K⟦X⟧) * classSeries K u c := rfl
  have hterm (k : ℕ) (_ : k ∈ Finset.range (N + D + 1).succ) :
      coeff k (P : K⟦X⟧) * coeff (N + D + 1 - k) (classSeries K u c) =
        P.coeff k * if a = c then 1 else 0 := by
    rw [Polynomial.coeff_coe]
    rcases le_or_gt k D with hk | hk
    · rw [show N + D + 1 - k = N + (D - k) + 1 by omega, coeff_succ_classSeries,
        h _ (by omega)]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]
  rw [hs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_congr rfl hterm,
    ← Finset.sum_mul, Polynomial.eval_eq_sum_range' (n := (N + D + 1).succ) (by omega)]
  split_ifs <;> simp

/-- **The coefficient identity on one run.** Let `u N = ⋯ = u (N + D) = a` and let every `Pᵢ`
have degree at most `D`. The coefficient of `X ^ (N + D + 1)` in `∑ᵢ Pᵢ F_{v i}` is the sum of the
`Pᵢ(1)` over the indices with `v i = a`. -/
theorem coeff_sum_smul_classSeries_of_run {ι : Type*} (s : Finset ι) (v : ι → α) (P : ι → K[X])
    {u : ℕ → α} {a : α} {N D : ℕ} (hD : ∀ i ∈ s, (P i).natDegree ≤ D)
    (h : ∀ i ≤ D, u (N + i) = a) :
    coeff (N + D + 1) (∑ i ∈ s, P i • classSeries K u (v i)) =
      ∑ i ∈ s with v i = a, (P i).eval 1 := by
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_smul_classSeries_of_run (hD i hi) h]
  simp only [eq_comm]

/-- The coefficient identity on one run for a finite alphabet: inside a run of `a` of length
`D + 1`, the coefficient of `X ^ (N + D + 1)` in `∑_c P_c F_c` is `Pₐ(1)`. -/
theorem coeff_sum_smul_classSeries_eq_eval_one [Fintype α] (u : ℕ → α) (P : α → K[X]) (a : α)
    (N D : ℕ) (hD : ∀ c, (P c).natDegree ≤ D) (h : ∀ i ≤ D, u (N + i) = a) :
    coeff (N + D + 1) (∑ c, P c • classSeries K u c) = (P a).eval 1 := by
  simpa [Finset.filter_eq'] using
    coeff_sum_smul_classSeries_of_run Finset.univ id P (fun c _ ↦ hD c) h

/-- **Independence of class series over `K[X]`.** If `v` is injective and every symbol `v i` has
runs of every length in `u`, then the class series of the `v i` are linearly independent over
`K[X]`. -/
theorem linearIndependent_classSeries {ι : Type*} {v : ι → α} (hv : Function.Injective v)
    {u : ℕ → α} (h : ∀ i L, ∃ N, ∀ j < L, u (N + j) = v i) :
    LinearIndependent K[X] fun i ↦ classSeries K u (v i) := by
  have key (m : ℕ) : ∀ (s : Finset ι) (g : ι → K[X]),
      ∑ i ∈ s, g i • classSeries K u (v i) = 0 →
        ∀ i ∈ s, (Polynomial.X - Polynomial.C 1) ^ m ∣ g i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro s g hg
      have hroot (i : ι) (hi : i ∈ s) : (g i).IsRoot 1 := by
        obtain ⟨N, hN⟩ := h i (s.sup (fun j ↦ (g j).natDegree) + 1)
        have hc := coeff_sum_smul_classSeries_of_run s v g (a := v i) (N := N)
          (fun j hj ↦ Finset.le_sup (f := fun j ↦ (g j).natDegree) hj)
          fun j hj ↦ hN j (by omega)
        have hf : ({j ∈ s | v j = v i} : Finset ι) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton, hv.eq_iff]
          exact ⟨And.right, fun hj ↦ ⟨hj ▸ hi, hj⟩⟩
        rw [hg, map_zero, hf, Finset.sum_singleton] at hc
        exact hc.symm
      have hQ (i : ι) (hi : i ∈ s) :
          (Polynomial.X - Polynomial.C 1) * (g i /ₘ (Polynomial.X - Polynomial.C 1)) = g i :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.2 (hroot i hi)
      have hrel : ((Polynomial.X - Polynomial.C 1 : K[X]) : K⟦X⟧) *
          ∑ i ∈ s, (g i /ₘ (Polynomial.X - Polynomial.C 1)) • classSeries K u (v i) = 0 := by
        change (Polynomial.X - Polynomial.C 1 : K[X]) • (_ : K⟦X⟧) = 0
        rw [Finset.smul_sum, ← hg]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [smul_smul, hQ i hi]
      have hne : ((Polynomial.X - Polynomial.C 1 : K[X]) : K⟦X⟧) ≠ 0 := by
        rw [Ne, Polynomial.coe_eq_zero_iff]
        exact Polynomial.X_sub_C_ne_zero 1
      intro i hi
      rw [← hQ i hi, pow_succ']
      exact mul_dvd_mul_left _ (ih s _ ((mul_eq_zero.1 hrel).resolve_left hne) i hi)
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  have hdeg := Polynomial.natDegree_le_of_dvd (key ((g i).natDegree + 1) s g hg i hi) hne
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg
  omega

/-- **Independence of class series over `K(X)`.** If `v` is injective and every symbol `v i` has
runs of every length in `u`, then the class series of the `v i` are linearly independent over
`K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_ratFunc {ι : Type*} {v : ι → α} (hv : Function.Injective v)
    {u : ℕ → α} (h : ∀ i L, ∃ N, ∀ j < L, u (N + j) = v i) :
    LinearIndependent (RatFunc K) fun i ↦ (classSeries K u (v i) : K⸨X⸩) :=
  linearIndependent_ratFunc_iff.2 (linearIndependent_classSeries hv h)

/-- **The full family.** If every symbol has runs of every length in `u`, then the class series
of all symbols are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_ratFunc_of_forall {u : ℕ → α}
    (h : ∀ a L, ∃ N, ∀ i < L, u (N + i) = a) :
    LinearIndependent (RatFunc K) fun a ↦ (classSeries K u a : K⸨X⸩) :=
  linearIndependent_classSeries_ratFunc Function.injective_id h

/-- On a finite alphabet the class series add up to `X / (1 - X)`. -/
theorem one_sub_X_mul_sum_classSeries [Fintype α] (u : ℕ → α) :
    (1 - X) * ∑ a, classSeries K u a = X := by
  have hsum : ∑ a, classSeries K u a = X * mk 1 := by
    ext (_ | n)
    · simp [map_sum]
    · simp [map_sum, coeff_succ_X_mul]
  rw [hsum, mul_left_comm, mul_comm (1 - X), mk_one_mul_one_sub_eq_one K, mul_one]

omit [DecidableEq α] in
/-- **Replacing one member of an independent family by `1`.** Let `w` be a finite family of power
series, linearly independent over `K[X]`, with `p • 1 = q • ∑ₐ wₐ` for nonzero polynomials `p` and
`q`. Then `1` and the `wₐ` with `a ≠ a₀` are linearly independent over `K[X]`. -/
theorem linearIndependent_option_of_smul_one_eq_smul_sum [Fintype α] {w : α → K⟦X⟧}
    (hw : LinearIndependent K[X] w) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p • (1 : K⟦X⟧) = q • ∑ a, w a) (a₀ : α) :
    LinearIndependent K[X] fun i : Option {a // a ≠ a₀} ↦ i.elim 1 fun a ↦ w a := by
  classical
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  rw [Fintype.sum_option] at hg
  simp only [Option.elim] at hg
  let c : α → K[X] := fun a ↦ if ha : a = a₀ then 0 else g (some ⟨a, ha⟩)
  have hc : ∑ a, c a • w a = ∑ a : {a // a ≠ a₀}, g (some a) • w a := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ a₀]
    simp only [c, dite_true, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  have hrel : ∑ a, (g none * q + p * c a) • w a = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hc, ← h]
    rw [smul_comm (g none) p, ← smul_add, hg, smul_zero]
  have h₀ : g none = 0 := by
    simpa [c, hq] using hw _ hrel a₀
  rintro (_ | ⟨a, ha⟩)
  · exact h₀
  · simpa [c, h₀, hp, ha] using hw _ hrel a

/-- On a finite alphabet where every symbol has runs of every length in `u`, the constant `1` and
the class series of all symbols other than `a₀` are linearly independent over `K[X]`. -/
theorem linearIndependent_option_classSeries [Finite α] {u : ℕ → α}
    (h : ∀ a L, ∃ N, ∀ i < L, u (N + i) = a) (a₀ : α) :
    LinearIndependent K[X] fun i : Option {a // a ≠ a₀} ↦
      i.elim 1 fun a ↦ classSeries K u a.val := by
  have := Fintype.ofFinite α
  have h1X : (1 - Polynomial.X : K[X]) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  refine linearIndependent_option_of_smul_one_eq_smul_sum
    (linearIndependent_classSeries Function.injective_id h) Polynomial.X_ne_zero h1X ?_ a₀
  change ((Polynomial.X : K[X]) : K⟦X⟧) * 1 = ((1 - Polynomial.X : K[X]) : K⟦X⟧) * _
  simpa using (one_sub_X_mul_sum_classSeries u).symm

/-- **The omitted-class version.** On a finite alphabet where every symbol has runs of every
length in `u`, the constant `1` and the class series of all symbols other than `a₀` are linearly
independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_option_classSeries_ratFunc [Finite α] {u : ℕ → α}
    (h : ∀ a L, ∃ N, ∀ i < L, u (N + i) = a) (a₀ : α) :
    LinearIndependent (RatFunc K) fun i : Option {a // a ≠ a₀} ↦
      i.elim 1 fun a ↦ (classSeries K u a.val : K⸨X⸩) := by
  convert linearIndependent_ratFunc_iff.2 (linearIndependent_option_classSeries (K := K) h a₀)
    using 2 with i
  rcases i with _ | a <;> simp

/-- The class series of `3` modulo `4` among the odd primes has the binary digits of Rokicki's
constant as coefficients: `bₖ` is the coefficient of `X ^ (k + 1)`. -/
theorem coeff_succ_classSeries_coprimePrimeUnit_four (k : ℕ) :
    coeff (k + 1) (classSeries K (coprimePrimeUnit 4) (-1)) = (Real.rokickiDigit k : K) := by
  have hk : coprimePrimeUnit 4 k = -1 ↔ Nat.nth Nat.Prime (k + 1) % 4 = 3 := by
    rw [Units.ext_iff, coe_coprimePrimeUnit, coprimePrime_four, oddPrime, Units.val_neg,
      Units.val_one, show (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide,
      ZMod.natCast_eq_natCast_iff']
  rw [coeff_succ_classSeries, Real.rokickiDigit]
  by_cases h : Nat.nth Nat.Prime (k + 1) % 4 = 3 <;> simp [hk, h]

namespace ShiuHypothesis

variable {q : ℕ} [NeZero q]

/-- Under Shiu's theorem, the class series of the residues modulo `q` of the consecutive primes
coprime to `q` are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_ratFunc (h : ShiuHypothesis q) :
    LinearIndependent (RatFunc K) fun a ↦ (classSeries K (coprimePrimeUnit q) a : K⸨X⸩) :=
  linearIndependent_classSeries_ratFunc_of_forall h.exists_run

/-- Under Shiu's theorem, `1` and the class series of all unit classes modulo `q` but one, for the
consecutive primes coprime to `q`, are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_option_classSeries_ratFunc (h : ShiuHypothesis q) (a₀ : (ZMod q)ˣ) :
    LinearIndependent (RatFunc K) fun i : Option {a // a ≠ a₀} ↦
      i.elim 1 fun a ↦ (classSeries K (coprimePrimeUnit q) a.val : K⸨X⸩) :=
  _root_.RokickiConstant.linearIndependent_option_classSeries_ratFunc h.exists_run a₀

/-- Under Shiu's theorem, the class series of the unit classes modulo `q` in the sequence of all
primes `p₀ = 2, p₁ = 3, …` are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_nthPrime_ratFunc (h : ShiuHypothesis q) :
    LinearIndependent (RatFunc K) fun a : (ZMod q)ˣ ↦
      (classSeries K (fun n ↦ (Nat.nth Nat.Prime n : ZMod q)) (a : ZMod q) : K⸨X⸩) := by
  refine _root_.RokickiConstant.linearIndependent_classSeries_ratFunc Units.val_injective
    fun a L ↦ ?_
  obtain ⟨k, hk⟩ := h (a : ZMod q).val (ZMod.val_coe_unit_coprime a) L
  refine ⟨k, fun i hi ↦ ?_⟩
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hk i hi), ZMod.natCast_zmod_val]

/-- Under Shiu's theorem for `q = 4`, `1` and the series `∑ₖ bₖ X ^ (k + 1)` of the binary digits
of Rokicki's constant are linearly independent over `K[X]`. -/
theorem linearIndependent_one_classSeries_four (h : ShiuHypothesis 4) :
    LinearIndependent K[X] ![1, classSeries K (coprimePrimeUnit 4) (-1)] := by
  have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
  convert (linearIndependent_option_classSeries (K := K) h.exists_run 1).comp
    ![none, some ⟨-1, hne⟩] (by intro i j; fin_cases i <;> fin_cases j <;> simp) using 1
  ext i : 1
  fin_cases i <;> rfl

/-- **The digit series of Rokicki's constant is not rational over any field**, under Shiu's
theorem for `q = 4`: `1` and `∑ₖ bₖ X ^ (k + 1)` are linearly independent over `K(X)`. -/
theorem linearIndependent_one_classSeries_four_ratFunc (h : ShiuHypothesis 4) :
    LinearIndependent (RatFunc K)
      ![1, (classSeries K (coprimePrimeUnit 4) (-1) : K⸨X⸩)] := by
  convert linearIndependent_ratFunc_iff.2 (h.linearIndependent_one_classSeries_four (K := K))
    using 1
  ext i : 1
  fin_cases i <;> simp

/-- Under Shiu's theorem for `q = 4`, no nonzero polynomial multiple of the digit series
`∑ₖ bₖ X ^ (k + 1)` of Rokicki's constant is a polynomial, over any field `K`. -/
theorem polynomial_mul_classSeries_four_ne (h : ShiuHypothesis 4) {P Q : K[X]} (hQ : Q ≠ 0) :
    (Q : K⟦X⟧) * classSeries K (coprimePrimeUnit 4) (-1) ≠ P := by
  intro hPQ
  refine hQ (LinearIndependent.pair_iff.1 (h.linearIndependent_one_classSeries_four (K := K))
    (-P) Q ?_).2
  change ((-P : K[X]) : K⟦X⟧) * 1 + (Q : K⟦X⟧) * _ = 0
  rw [hPQ]
  simp

end ShiuHypothesis

end RokickiConstant
