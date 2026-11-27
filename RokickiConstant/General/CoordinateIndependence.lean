/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.Basic
import RokickiConstant.General.BitCoordinates
import RokickiConstant.General.ResidueRuns

/-!
# Linear independence of the prime-bit coordinates

The prime-bit coordinate `ρⱼ` (`Real.primeBitCoordinate j`) is the number whose `k`-th binary digit
is the bit of weight `2 ^ j` of the `k`-th odd prime. The coordinate `ρ₀` is `1` and `ρ₁` is
Rokicki's constant `ρ` itself, the original constant built from the primes `p ≡ 3 (mod 4)`
(`Real.primeBitCoordinate_zero`, `Real.primeBitCoordinate_one`). This file shows that the whole
countable family `ρ₀, ρ₁, ρ₂, …` is linearly independent over `ℚ`, assuming Shiu's theorem on
strings of congruent primes at the moduli `2 ^ k`.

A rational relation `∑_{j < k} cⱼ ρⱼ = 0` evaluates one rational weight
`w(x) = ∑_{j < k} cⱼ ⌊x / 2 ^ j⌋ mod 2` on the odd residues `x` modulo `2 ^ k` along the odd primes,
which are exactly the primes coprime to `2 ^ k`. Under `ShiuHypothesis (2 ^ k)` the classification
of weighted residue constants forces `w` to be constant, and then zero. Evaluating `w` at `1` gives
`c₀ = 0`, and evaluating it at `1 + 2 ^ j` gives `cⱼ = 0`.

The same argument applies to the products of bits at the same position: for a finite set `S` of
positive bit indices, the number `ρ_S` whose `k`-th binary digit is `∏_{j ∈ S}` (bit `j` of the
`k`-th odd prime), with `ρ_∅ = 1`. These numbers are again linearly independent over `ℚ`. The
proof evaluates the weight at the residues `1 + ∑_{j ∈ S} 2 ^ j`, where the matrix of the bit
products is the zeta matrix of the inclusion order on finite sets, which is unitriangular.

## Main definitions

* `RokickiConstant.primeBitProduct S k`: the product over `j ∈ S` of the bits of weight `2 ^ j`
  of the `k`-th odd prime.
* `Real.primeBitMonomial S`: the bit-product constant `ρ_S`, with `ρ_∅ = 1` and `ρ_{j} = ρⱼ`.

## Main statements

* `RokickiConstant.ShiuHypothesis.linearIndependent_primeBitCoordinate`: under Shiu's theorem
  modulo `2 ^ k`, the coordinates `ρ₀, …, ρₖ₋₁` are linearly independent over `ℚ`.
* `Real.linearIndependent_primeBitCoordinate`: under Shiu's theorem modulo every `2 ^ k`, the
  whole family `ρ₀, ρ₁, ρ₂, …` is linearly independent over `ℚ`.
* `Real.irrational_primeBitCoordinate`: every coordinate `ρⱼ` with `j ≥ 1` is irrational.
* `Real.card_add_one_le_finrank_of_primeBitCoordinate_mem`: a `ℚ`-subspace of `ℝ` of dimension
  `d` containing `1` contains at most `d - 1` coordinates `ρⱼ` with `j ≥ 1`. In particular a
  real subfield of degree `d` over `ℚ`, for instance a real embedding of a number field of
  degree `d`, contains at most `d - 1` of them
  (`Real.ncard_setOf_primeBitCoordinate_mem_le`,
  `Real.ncard_setOf_primeBitCoordinate_mem_range_le`).
* `Real.transcendental_rokickiConstant_of_infinite`: if infinitely many coordinates lie in
  `ℚ(ρ)`, then Rokicki's constant `ρ` is transcendental.
* `RokickiConstant.ShiuHypothesis.eq_zero_of_sum_mul_primeBitMonomial_eq_zero`: under Shiu's
  theorem modulo `2 ^ k`, the constants `ρ_S` with `S ⊆ {1, …, k - 1}` are linearly independent.
* `Real.linearIndependent_primeBitMonomial`: under Shiu's theorem modulo every `2 ^ k`, the
  bit-product constants `ρ_S` over the finite sets `S` of positive bit indices are linearly
  independent over `ℚ`.

## Tags

Rokicki's constant, binary expansion, bits of primes, linear independence, Shiu's theorem
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset Module

/-- Bit `j` of a sum of distinct powers of two `∑_{i ∈ S} 2 ^ i` is set exactly when `j ∈ S`. -/
theorem Nat.testBit_sum_two_pow (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit j = decide (j ∈ S) := by
  refine Finset.induction_on_max S (by simp) fun a s ha ih ↦ ?_
  · have hlt : ∑ i ∈ s, 2 ^ i < 2 ^ a := Nat.geomSum_lt le_rfl ha
    rw [sum_insert fun h ↦ (ha a h).false]
    rcases lt_trichotomy j a with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, ih]
      simp [hj.ne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp
    · have hlt' : 2 ^ a + ∑ i ∈ s, 2 ^ i < 2 ^ j :=
        calc 2 ^ a + ∑ i ∈ s, 2 ^ i < 2 ^ (a + 1) := by rw [pow_succ]; omega
          _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
      rw [Nat.testBit_lt_two_pow hlt']
      simp only [mem_insert, false_eq_decide_iff, not_or]
      exact ⟨hj.ne', fun h ↦ (ha j h).asymm hj⟩

/-- The bit of weight `2 ^ j` of a sum of distinct powers of two `∑_{i ∈ S} 2 ^ i` is `1` exactly
when `j ∈ S`. -/
theorem Nat.sum_two_pow_div_two_pow_mod_two (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i) / 2 ^ j % 2 = if j ∈ S then 1 else 0 := by
  have h := Nat.testBit_eq_decide_div_mod_eq (x := ∑ i ∈ S, 2 ^ i) (i := j)
  rw [Nat.testBit_sum_two_pow] at h
  have hlt := Nat.mod_lt ((∑ i ∈ S, 2 ^ i) / 2 ^ j) two_pos
  split_ifs with hj <;> simp only [hj, decide_true, decide_false] at h
  · exact of_decide_eq_true h.symm
  · have := of_decide_eq_false h.symm
    omega

/-- For `j < k`, reduction modulo `2 ^ k` does not change the bit of weight `2 ^ j`. -/
theorem Nat.mod_two_pow_div_two_pow_mod_two {j k : ℕ} (hjk : j < k) (n : ℕ) :
    n % 2 ^ k / 2 ^ j % 2 = n / 2 ^ j % 2 := by
  rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

namespace RokickiConstant

/-- For `k ≥ 1` the primes coprime to `2 ^ k` are the odd primes. -/
theorem coprimePrime_two_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    coprimePrime (2 ^ k) n = oddPrime n := by
  have hp : (fun p : ℕ ↦ p.Prime ∧ p.Coprime (2 ^ k)) = fun p ↦ p.Prime ∧ p.Coprime 4 := by
    funext p
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by omega),
      Nat.coprime_pow_right_iff (by omega)]
  rw [← coprimePrime_four, coprimePrime, coprimePrime, hp]

namespace ShiuHypothesis

open Real

/-- **Periodic weights on the odd primes**, under Shiu's theorem modulo `2 ^ k`: if a rational
weight `f` of period `2 ^ k` has `∑ₙ f(pₙ) / 2 ^ (n + 1) = 0` along the odd primes `pₙ`, then `f`
vanishes at every odd number. -/
theorem eq_zero_of_tsum_oddPrime_eq_zero {k : ℕ} (h : ShiuHypothesis (2 ^ k)) (hk : 1 ≤ k)
    {f : ℕ → ℚ} (hf : ∀ n, f (n % 2 ^ k) = f n)
    (h0 : ∑' n : ℕ, (f (oddPrime n) : ℝ) / 2 ^ (n + 1) = 0) {x : ℕ} (hx : Odd x) : f x = 0 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  set w : (ZMod (2 ^ k))ˣ → ℚ := fun u ↦ f (u : ZMod (2 ^ k)).val
  have hw (n : ℕ) : w (coprimePrimeUnit (2 ^ k) n) = f (oddPrime n) := by
    simp only [w, coe_coprimePrimeUnit, ZMod.val_natCast, coprimePrime_two_pow hk, hf]
  have hsum : weightedResidueConstant (2 ^ k) 2 w = ((0 : ℚ) : ℝ) := by
    simpa only [weightedResidueConstant, hw, Nat.cast_ofNat, Rat.cast_zero] using h0
  have hconst := (h.exists_weightedResidueConstant_eq_ratCast_iff le_rfl w).1 ⟨0, hsum⟩
  have hw1 : w 1 = 0 := by
    rw [show w = fun _ ↦ w 1 from funext fun u ↦ hconst u 1,
      weightedResidueConstant_const le_rfl] at hsum
    have hsum' : w 1 / ((2 : ℕ) - 1 : ℚ) = 0 := by exact_mod_cast hsum
    norm_num at hsum'
    exact hsum'
  have hcop : x.Coprime (2 ^ k) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).2 (Nat.coprime_two_right.2 hx)
  have hx' := hconst (ZMod.unitOfCoprime x hcop) 1
  simp only [w, ZMod.coe_unitOfCoprime, ZMod.val_natCast, hf] at hx'
  rw [hx']
  exact hw1

/-- **Rational relations among the coordinates `ρⱼ`, `j < k`**, under Shiu's theorem modulo
`2 ^ k`: a vanishing rational combination of them has all coefficients zero. -/
theorem eq_zero_of_sum_mul_primeBitCoordinate_eq_zero {k : ℕ} (h : ShiuHypothesis (2 ^ k))
    {s : Finset ℕ} (hs : ∀ j ∈ s, j < k) {c : ℕ → ℚ}
    (hc : ∑ j ∈ s, (c j : ℝ) * primeBitCoordinate j = 0) {j : ℕ} (hj : j ∈ s) : c j = 0 := by
  have hk : 1 ≤ k := by have := hs j hj; omega
  set f : ℕ → ℚ := fun x ↦ ∑ i ∈ s, c i * (x / 2 ^ i % 2 : ℕ)
  have hf (n : ℕ) : f (n % 2 ^ k) = f n :=
    sum_congr rfl fun i hi ↦ by rw [Nat.mod_two_pow_div_two_pow_mod_two (hs i hi)]
  have hsummable (i : ℕ) : Summable fun n : ℕ ↦ (primeBit i n : ℝ) / 2 ^ (n + 1) := by
    simpa using summable_div_pow_of_abs_le (b := 2) (B := 1) le_rfl fun n ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast primeBit_le_one i n
  have h0 : ∑' n : ℕ, (f (oddPrime n) : ℝ) / 2 ^ (n + 1) = 0 := by
    have hterm (n : ℕ) : (f (oddPrime n) : ℝ) / 2 ^ (n + 1) =
        ∑ i ∈ s, (c i : ℝ) * ((primeBit i n : ℝ) / 2 ^ (n + 1)) := by
      simp only [f, primeBit, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, sum_div, mul_div]
    rw [tsum_congr hterm, Summable.tsum_finsetSum fun i _ ↦ (hsummable i).mul_left _]
    simpa only [tsum_mul_left, primeBitCoordinate] using hc
  have hval (T : Finset ℕ) : f (∑ i ∈ insert 0 T, 2 ^ i) = ∑ i ∈ s with i ∈ insert 0 T, c i := by
    simp only [f, Nat.sum_two_pow_div_two_pow_mod_two, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hodd (T : Finset ℕ) : Odd (∑ i ∈ insert 0 T, 2 ^ i) := by
    have := Nat.sum_two_pow_div_two_pow_mod_two (insert 0 T) 0
    rw [pow_zero, Nat.div_one] at this
    simpa [Nat.odd_iff] using this
  have hzero (T : Finset ℕ) : ∑ i ∈ s with i ∈ insert 0 T, c i = 0 := by
    rw [← hval]
    exact h.eq_zero_of_tsum_oddPrime_eq_zero hk hf h0 (hodd T)
  have hc0 : 0 ∈ s → c 0 = 0 := fun h0s ↦ by
    have := hzero ∅
    rw [insert_empty, sum_filter, sum_eq_single_of_mem 0 h0s fun i _ hi ↦ by simp [hi]] at this
    simpa using this
  rcases eq_or_ne j 0 with rfl | hj0
  · exact hc0 hj
  · have := hzero {j}
    rw [sum_filter, sum_eq_single_of_mem j hj fun i hi hij ↦ ?_] at this
    · simpa using this
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [hc0 hi]
    · simp [hi0, hij]

/-- **Linear independence of the first `k` coordinates**, under Shiu's theorem modulo `2 ^ k`:
the numbers `ρ₀ = 1, ρ₁ = ρ, ρ₂, …, ρₖ₋₁` are linearly independent over `ℚ`. -/
theorem linearIndependent_primeBitCoordinate {k : ℕ} (h : ShiuHypothesis (2 ^ k)) :
    LinearIndependent ℚ fun j : Fin k ↦ primeBitCoordinate j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set c : ℕ → ℚ := fun j ↦ if hj : j < k then g ⟨j, hj⟩ else 0
  have hsum : ∑ j ∈ range k, (c j : ℝ) * primeBitCoordinate j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (c j : ℝ) * primeBitCoordinate j), ← hg]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [c, Rat.smul_def]
  have := h.eq_zero_of_sum_mul_primeBitCoordinate_eq_zero (fun j hj ↦ mem_range.1 hj) hsum
    (mem_range.2 i.2)
  simpa [c] using this

end ShiuHypothesis

end RokickiConstant

namespace Real

open RokickiConstant IntermediateField

/-- **Linear independence of the prime-bit coordinates**, under Shiu's theorem modulo every
`2 ^ k`: the countable family `ρ₀ = 1, ρ₁ = ρ, ρ₂, ρ₃, …` is linearly independent over `ℚ`. -/
theorem linearIndependent_primeBitCoordinate (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    LinearIndependent ℚ primeBitCoordinate := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hs (j : ℕ) (hj : j ∈ s) : j < s.sup id + 2 := by
    have := le_sup (f := id) hj
    simp only [id] at this
    omega
  refine (h _ (by omega)).eq_zero_of_sum_mul_primeBitCoordinate_eq_zero hs ?_ hi
  simpa only [Rat.smul_def] using hg

/-- Under Shiu's theorem modulo every `2 ^ k`, distinct bit positions give distinct
coordinates. -/
theorem primeBitCoordinate_injective (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    Function.Injective primeBitCoordinate :=
  (linearIndependent_primeBitCoordinate h).injective

/-- Under Shiu's theorem modulo `2 ^ (j + 1)`, the coordinate `ρⱼ` with `j ≥ 1` is
irrational. -/
theorem irrational_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) (h : ShiuHypothesis (2 ^ (j + 1))) :
    Irrational (primeBitCoordinate j) := by
  rintro ⟨r, hr⟩
  have hj0 : (0 : ℕ) ≠ j := by omega
  have := h.eq_zero_of_sum_mul_primeBitCoordinate_eq_zero (s := {0, j})
    (c := fun i ↦ if i = 0 then r else -1)
    (fun i hi ↦ by simp only [mem_insert, mem_singleton] at hi; omega) (j := j) ?_ (by simp)
  · simp [hj0.symm] at this
  · rw [sum_pair hj0, primeBitCoordinate_zero, ← hr]
    simp [hj0.symm]

/-- Under Shiu's theorem modulo every `2 ^ k`, Rokicki's constant `ρ = ρ₁` is not a rational
combination of `1` and the higher coordinates `ρⱼ`, `j ≥ 2`. -/
theorem rokickiConstant_notMem_span (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    rokickiConstant ∉ Submodule.span ℚ (insert 1 (primeBitCoordinate '' Set.Ici 2)) := by
  have := (linearIndependent_primeBitCoordinate h).notMem_span_image
    (s := insert 0 (Set.Ici 2)) (x := 1) (by simp)
  rwa [Set.image_insert_eq, primeBitCoordinate_zero, primeBitCoordinate_one] at this

/-- **Dimension bound**, under Shiu's theorem modulo every `2 ^ k`: a finite-dimensional
`ℚ`-subspace `V` of `ℝ` containing the coordinates `ρⱼ`, `j ∈ t`, has dimension at least `#t`. -/
theorem card_le_finrank_of_primeBitCoordinate_mem (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] {t : Finset ℕ}
    (ht : ∀ j ∈ t, primeBitCoordinate j ∈ V) : #t ≤ finrank ℚ V := by
  set y : t → V := fun j ↦ ⟨primeBitCoordinate j, ht j j.2⟩
  have hy : LinearIndependent ℚ y :=
    .of_comp V.subtype ((linearIndependent_primeBitCoordinate h).comp _ Subtype.val_injective)
  simpa using hy.fintype_card_le_finrank

/-- **Dimension bound with the constant `1`**, under Shiu's theorem modulo every `2 ^ k`: if a
finite-dimensional `ℚ`-subspace `V` of `ℝ` contains `1` and the coordinates `ρⱼ` for the positive
indices `j ∈ s`, then `#s + 1 ≤ dim V`. -/
theorem card_add_one_le_finrank_of_primeBitCoordinate_mem
    (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V]
    (h1 : (1 : ℝ) ∈ V) {s : Finset ℕ} (hs0 : 0 ∉ s) (hs : ∀ j ∈ s, primeBitCoordinate j ∈ V) :
    #s + 1 ≤ finrank ℚ V := by
  rw [← card_insert_of_notMem hs0]
  refine card_le_finrank_of_primeBitCoordinate_mem h V fun j hj ↦ ?_
  rcases mem_insert.1 hj with rfl | hj
  · rwa [primeBitCoordinate_zero]
  · exact hs j hj

/-- Under Shiu's theorem modulo every `2 ^ k`, a finite-dimensional `ℚ`-subspace of `ℝ` contains
only finitely many coordinates `ρⱼ`. -/
theorem finite_setOf_primeBitCoordinate_mem (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] : {j | primeBitCoordinate j ∈ V}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank ℚ V + 1)
  have := card_le_finrank_of_primeBitCoordinate_mem h V fun j hj ↦ ht hj
  omega

/-- Under Shiu's theorem modulo every `2 ^ k`, a `ℚ`-subspace of `ℝ` of finite dimension `d`
containing `1` contains at most `d - 1` coordinates `ρⱼ` with `j ≥ 1`. -/
theorem ncard_setOf_primeBitCoordinate_mem_le (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] (h1 : (1 : ℝ) ∈ V) :
    {j | 1 ≤ j ∧ primeBitCoordinate j ∈ V}.ncard ≤ finrank ℚ V - 1 := by
  have hfin : {j | 1 ≤ j ∧ primeBitCoordinate j ∈ V}.Finite :=
    (finite_setOf_primeBitCoordinate_mem h V).subset fun j hj ↦ hj.2
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have := card_add_one_le_finrank_of_primeBitCoordinate_mem h V h1
    (s := hfin.toFinset) (by simp) fun j hj ↦ ((Set.Finite.mem_toFinset hfin).1 hj).2
  omega

/-- A real number lies in the range of the `ℚ`-linear inclusion of a real subfield exactly when
it lies in the subfield. -/
private theorem mem_range_val_iff (K : IntermediateField ℚ ℝ) {x : ℝ} :
    x ∈ LinearMap.range K.val.toLinearMap ↔ x ∈ K :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Under Shiu's theorem modulo every `2 ^ k`, a real subfield of finite degree over `ℚ` contains
only finitely many coordinates `ρⱼ`. -/
theorem finite_setOf_primeBitCoordinate_mem_intermediateField
    (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] : {j | primeBitCoordinate j ∈ K}.Finite := by
  simpa only [mem_range_val_iff] using
    finite_setOf_primeBitCoordinate_mem h (LinearMap.range K.val.toLinearMap)

/-- **Degree bound**, under Shiu's theorem modulo every `2 ^ k`: a real subfield `K` of degree
`d` over `ℚ` contains at most `d - 1` coordinates `ρⱼ` with `j ≥ 1`. -/
theorem ncard_setOf_primeBitCoordinate_mem_intermediateField_le
    (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] :
    {j | 1 ≤ j ∧ primeBitCoordinate j ∈ K}.ncard ≤ finrank ℚ K - 1 := by
  have := ncard_setOf_primeBitCoordinate_mem_le h (LinearMap.range K.val.toLinearMap)
    ⟨1, map_one K.val⟩
  simp only [mem_range_val_iff] at this
  exact this.trans (Nat.sub_le_sub_right (LinearMap.finrank_range_le _) 1)

/-- **Degree bound for number fields**, under Shiu's theorem modulo every `2 ^ k`: the image of a
real embedding `σ` of a number field `K` of degree `d` contains at most `d - 1` coordinates `ρⱼ`
with `j ≥ 1`. -/
theorem ncard_setOf_primeBitCoordinate_mem_range_le (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ) :
    {j | 1 ≤ j ∧ primeBitCoordinate j ∈ Set.range σ}.ncard ≤ finrank ℚ K - 1 := by
  have := ncard_setOf_primeBitCoordinate_mem_le h (LinearMap.range σ.toRatAlgHom.toLinearMap)
    ⟨1, map_one σ⟩
  simp only [LinearMap.mem_range, AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply] at this
  exact this.trans (Nat.sub_le_sub_right (LinearMap.finrank_range_le _) 1)

/-- Under Shiu's theorem modulo every `2 ^ k`, if infinitely many coordinates `ρⱼ` lie in the
field `ℚ(x)` generated by a real number `x`, then `x` is transcendental. -/
theorem transcendental_of_infinite_setOf_primeBitCoordinate_mem_adjoin
    (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) {x : ℝ}
    (hx : {j | primeBitCoordinate j ∈ ℚ⟮x⟯}.Infinite) : Transcendental ℚ x := fun halg ↦
  have := adjoin.finiteDimensional halg.isIntegral
  hx (finite_setOf_primeBitCoordinate_mem_intermediateField h ℚ⟮x⟯)

/-- Under Shiu's theorem modulo every `2 ^ k`, if infinitely many coordinates `ρⱼ` are rational
polynomials `P(x)` in a real number `x`, then `x` is transcendental. -/
theorem transcendental_of_infinite_setOf_exists_aeval_eq_primeBitCoordinate
    (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) {x : ℝ}
    (hx : {j | ∃ P : Polynomial ℚ, Polynomial.aeval x P = primeBitCoordinate j}.Infinite) :
    Transcendental ℚ x := by
  refine transcendental_of_infinite_setOf_primeBitCoordinate_mem_adjoin h
    (hx.mono fun j hj ↦ ?_)
  obtain ⟨P, hP⟩ := hj
  change primeBitCoordinate j ∈ ℚ⟮x⟯
  rw [← hP]
  exact algebra_adjoin_le_adjoin ℚ {x} (Polynomial.aeval_mem_adjoin_singleton ℚ x)

/-- **A criterion for the transcendence of Rokicki's constant**, under Shiu's theorem modulo every
`2 ^ k`: if infinitely many coordinates `ρⱼ` lie in `ℚ(ρ)`, then `ρ` is transcendental. -/
theorem transcendental_rokickiConstant_of_infinite (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    (hx : {j | primeBitCoordinate j ∈ ℚ⟮rokickiConstant⟯}.Infinite) :
    Transcendental ℚ rokickiConstant :=
  transcendental_of_infinite_setOf_primeBitCoordinate_mem_adjoin h hx

end Real

namespace RokickiConstant

/-- The product over `j ∈ S` of the bits of weight `2 ^ j` of the `k`-th odd prime: `1` exactly
when all these bits are `1`. -/
noncomputable def primeBitProduct (S : Finset ℕ) (k : ℕ) : ℕ := ∏ j ∈ S, primeBit j k

/-- Products of prime bits are binary digits. -/
theorem primeBitProduct_le_one (S : Finset ℕ) (k : ℕ) : primeBitProduct S k ≤ 1 :=
  prod_induction _ (· ≤ 1) (fun _ _ ha hb ↦ Nat.mul_le_mul ha hb) le_rfl
    fun j _ ↦ primeBit_le_one j k

end RokickiConstant

namespace Real

open RokickiConstant

/-- The **bit-product constant** `ρ_S`: the number whose `k`-th binary digit is the product over
`j ∈ S` of the bits of weight `2 ^ j` of the `k`-th odd prime. -/
noncomputable def primeBitMonomial (S : Finset ℕ) : ℝ :=
  ∑' k : ℕ, (primeBitProduct S k : ℝ) / 2 ^ (k + 1)

/-- The empty product gives the all-ones digit string, `ρ_∅ = 1`. -/
theorem primeBitMonomial_empty : primeBitMonomial ∅ = 1 := by
  rw [← primeBitCoordinate_zero]
  simp [primeBitMonomial, primeBitProduct, primeBitCoordinate, primeBit_zero]

/-- A single bit position gives the prime-bit coordinate, `ρ_{j} = ρⱼ`. -/
theorem primeBitMonomial_singleton (j : ℕ) : primeBitMonomial {j} = primeBitCoordinate j := by
  simp [primeBitMonomial, primeBitProduct, primeBitCoordinate]

/-- The last bit of an odd prime is `1`, so position `0` does not change a bit product. -/
theorem primeBitMonomial_insert_zero (S : Finset ℕ) :
    primeBitMonomial (insert 0 S) = primeBitMonomial S := by
  by_cases h : 0 ∈ S
  · rw [insert_eq_of_mem h]
  · simp [primeBitMonomial, primeBitProduct, prod_insert h, primeBit_zero]

end Real

namespace RokickiConstant.ShiuHypothesis

open Real

/-- **Rational relations among the bit-product constants at level `2 ^ k`**, under Shiu's theorem
modulo `2 ^ k`: a vanishing rational combination of the constants `ρ_S`, over sets `S` of positive
bit positions below `k`, has all coefficients zero. -/
theorem eq_zero_of_sum_mul_primeBitMonomial_eq_zero {k : ℕ} (h : ShiuHypothesis (2 ^ k))
    {t : Finset (Finset ℕ)} (ht : ∀ S ∈ t, 0 ∉ S ∧ ∀ j ∈ S, j < k) {c : Finset ℕ → ℚ}
    (hc : ∑ S ∈ t, (c S : ℝ) * primeBitMonomial S = 0) {S : Finset ℕ} (hS : S ∈ t) :
    c S = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty (T : Finset ℕ) (hT : T ∈ t) : T = ∅ :=
      eq_empty_iff_forall_notMem.2 fun j hj ↦ Nat.not_lt_zero j ((ht T hT).2 j hj)
    rw [sum_eq_single_of_mem S hS fun T hT hTS ↦
        absurd ((hempty T hT).trans (hempty S hS).symm) hTS,
      hempty S hS, primeBitMonomial_empty, mul_one] at hc
    rw [hempty S hS]
    exact_mod_cast hc
  set f : ℕ → ℚ := fun x ↦ ∑ T ∈ t, c T * (∏ j ∈ T, x / 2 ^ j % 2 : ℕ)
  have hf (n : ℕ) : f (n % 2 ^ k) = f n :=
    sum_congr rfl fun T hT ↦ by
      rw [prod_congr rfl fun j hj ↦ Nat.mod_two_pow_div_two_pow_mod_two ((ht T hT).2 j hj) n]
  have hsummable (T : Finset ℕ) :
      Summable fun n : ℕ ↦ (primeBitProduct T n : ℝ) / 2 ^ (n + 1) := by
    simpa using summable_div_pow_of_abs_le (b := 2) (B := 1) le_rfl fun n ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast primeBitProduct_le_one T n
  have h0 : ∑' n : ℕ, (f (oddPrime n) : ℝ) / 2 ^ (n + 1) = 0 := by
    have hterm (n : ℕ) : (f (oddPrime n) : ℝ) / 2 ^ (n + 1) =
        ∑ T ∈ t, (c T : ℝ) * ((primeBitProduct T n : ℝ) / 2 ^ (n + 1)) := by
      simp only [f, primeBitProduct, primeBit, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
        sum_div, mul_div]
    rw [tsum_congr hterm, Summable.tsum_finsetSum fun T _ ↦ (hsummable T).mul_left _]
    simpa only [tsum_mul_left, primeBitMonomial] using hc
  have hodd (R : Finset ℕ) : Odd (∑ i ∈ insert 0 R, 2 ^ i) := by
    have := Nat.sum_two_pow_div_two_pow_mod_two (insert 0 R) 0
    rw [pow_zero, Nat.div_one] at this
    simpa [Nat.odd_iff] using this
  have hzero (R : Finset ℕ) : ∑ T ∈ t, c T * (if T ⊆ insert 0 R then 1 else 0) = 0 := by
    refine Eq.trans (sum_congr rfl fun T _ ↦ ?_)
      (h.eq_zero_of_tsum_oddPrime_eq_zero hk hf h0 (hodd R))
    simp only [Nat.sum_two_pow_div_two_pow_mod_two, prod_boole, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, subset_iff]
  suffices H : ∀ n, ∀ S ∈ t, #S = n → c S = 0 from H _ S hS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hn
    have := hzero S
    rw [sum_eq_single_of_mem S hS fun T hT hTS ↦ ?_] at this
    · simpa [subset_insert] using this
    · split_ifs with hsub
      · have hTS' : T ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, hTS⟩
          rcases mem_insert.1 (hsub hj) with rfl | hj'
          · exact absurd hj (ht T hT).1
          · exact hj'
        rw [ih _ (hn ▸ card_lt_card hTS') T hT rfl, zero_mul]
      · rw [mul_zero]

end RokickiConstant.ShiuHypothesis

namespace Real

open RokickiConstant

/-- **Linear independence of the bit-product constants**, under Shiu's theorem modulo every
`2 ^ k`: the constants `ρ_S`, over the finite sets `S` of positive bit positions, are linearly
independent over `ℚ`. The constant `ρ_∅ = 1` and the coordinates `ρ_{j} = ρⱼ` are among them. -/
theorem linearIndependent_primeBitMonomial (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    LinearIndependent ℚ fun S : {S : Finset ℕ // 0 ∉ S} ↦ primeBitMonomial S := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  set k := (s.sup fun T ↦ T.1.sup id) + 2
  have hs (T : {S : Finset ℕ // 0 ∉ S}) (hT : T ∈ s) (j : ℕ) (hj : j ∈ T.1) : j < k := by
    have h₁ := le_sup (f := id) hj
    have h₂ := le_sup (f := fun T : {S : Finset ℕ // 0 ∉ S} ↦ T.1.sup id) hT
    simp only [id] at h₁ h₂
    omega
  set c : Finset ℕ → ℚ := fun S ↦ if hS : 0 ∉ S then g ⟨S, hS⟩ else 0
  have := (h k (by omega)).eq_zero_of_sum_mul_primeBitMonomial_eq_zero
    (t := s.map (Function.Embedding.subtype _)) (c := c) ?_ ?_ (mem_map_of_mem _ hi)
  · simpa [c, i.2] using this
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_map.1 hS
    exact ⟨T.2, hs T hT⟩
  · rw [sum_map]
    refine (sum_congr rfl fun T _ ↦ ?_).trans hg
    simp [c, T.2, Rat.smul_def]

end Real
