/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant.General.ErdosPrimeSeries

/-!
# Rational independence of the finite-bit sections of the Erdős prime series

The `k`-bit section `Sₖ` (`RokickiConstant.ErdosPrimeSeries.bitSection k`) of the series
`S = ∑ pₙ / 2 ^ (n + 1)` of Erdős problem 251 keeps the first term `2 / 2` and the lowest `k` bits
of every odd prime. In terms of the prime-bit coordinates `ρⱼ`,

`Sₖ = 1 + (ρ₀ + 2 ρ₁ + ⋯ + 2 ^ (k - 1) ρₖ₋₁) / 2`, with `ρ₀ = 1`,

so `S₁ = 3 / 2` and `Sₖ₊₂ - Sₖ₊₁ = 2 ^ k ρₖ₊₁`. The family `1, S₂, S₃, …` is therefore obtained from
`ρ₀, ρ₁, ρ₂, …` by a triangular change of basis with nonzero diagonal, and is linearly
independent over `ℚ` exactly when the coordinates are. Under Shiu's theorem on strings of
congruent primes the coordinates are independent, hence so are the sections.

## Main statements

* `RokickiConstant.linearIndependent_of_sub_smul_mem_span`: a family that agrees with a nonzero
  multiple of the `n`-th member of an independent family, modulo the span of the earlier members,
  is independent.
* `RokickiConstant.linearIndependent_option_elim_of_exists_rat`: shifting every member of an
  independent family `1, v₀, v₁, …` by a rational number keeps it independent.
* `RokickiConstant.ShiuHypothesis.linearIndependent_bitSection`: under Shiu's theorem modulo
  `2 ^ k`, the numbers `1, S₂, …, Sₖ` are linearly independent over `ℚ`.
* `RokickiConstant.ErdosPrimeSeries.linearIndependent_bitSection`: under Shiu's theorem modulo
  every `2 ^ k`, the numbers `1, S₂, S₃, …` are linearly independent over `ℚ`.
* `RokickiConstant.ErdosPrimeSeries.eq_zero_of_add_sum_mul_bitSection_eq_zero`: the same
  statement as a vanishing rational relation.

## Tags

Erdős problem 251, prime series, binary digits, linear independence, Shiu's theorem
-/

open Set Submodule

namespace RokickiConstant

section Triangular

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b f : ℕ → V} {c : ℕ → K}

/-- **Triangular change of basis on an initial segment.** If `b₀, …, b_(N-1)` are independent
and each `fₙ` with `n < N` is `cₙ bₙ` with `cₙ ≠ 0` modulo the span of `b₀, …, b_(n-1)`, then
`f₀, …, f_(N-1)` are independent and span the same subspace. -/
theorem linearIndepOn_Iio_of_sub_smul_mem_span {N : ℕ} (hb : LinearIndepOn K b (Iio N))
    (hc : ∀ n < N, c n ≠ 0) (hf : ∀ n < N, f n - c n • b n ∈ span K (b '' Iio n)) :
    LinearIndepOn K f (Iio N) ∧ span K (f '' Iio N) = span K (b '' Iio N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIio : Iio (N + 1) = insert N (Iio N) := by
      ext n
      simp only [mem_Iio, mem_insert_iff]
      omega
    have hN : N ∉ Iio N := lt_irrefl N
    have hb' : LinearIndepOn K b (Iio N) := hb.mono (hIio ▸ subset_insert N (Iio N))
    obtain ⟨hfN, hspan⟩ := ih hb' (fun n hn ↦ hc n (by omega)) (fun n hn ↦ hf n (by omega))
    set W := span K (b '' Iio N)
    have hcN : c N ≠ 0 := hc N (by omega)
    have hw : f N - c N • b N ∈ W := hf N (by omega)
    have hbW : b N ∉ W := (hb'.notMem_span_iff).2 ⟨hIio ▸ hb, hN⟩
    have hspan' : span K (f '' Iio (N + 1)) = span K (b '' Iio (N + 1)) := by
      rw [hIio, image_insert_eq, image_insert_eq, span_insert, span_insert, hspan]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [span_singleton_le_iff_mem]
        have h := add_mem_sup (smul_mem _ (c N) (mem_span_singleton_self (b N))) hw
        rwa [add_sub_cancel] at h
      · rw [span_singleton_le_iff_mem]
        have h := sub_mem (smul_mem _ (c N)⁻¹ (mem_sup_left (mem_span_singleton_self (f N))))
          (smul_mem _ (c N)⁻¹ (mem_sup_right hw : f N - c N • b N ∈ K ∙ f N ⊔ W))
        rwa [← smul_sub, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hcN, one_smul] at h
    refine ⟨?_, hspan'⟩
    rw [hIio, linearIndepOn_insert hN]
    refine ⟨hfN, fun hmem ↦ hbW ?_⟩
    rw [hspan] at hmem
    have h := sub_mem hmem hw
    rw [sub_sub_cancel] at h
    exact (smul_mem_iff _ hcN).1 h

/-- **Triangular change of basis.** If `b` is independent and each `fₙ` is `cₙ bₙ` with `cₙ ≠ 0`
modulo the span of `b₀, …, b_(n-1)`, then `f` is independent. -/
theorem linearIndependent_of_sub_smul_mem_span (hb : LinearIndependent K b)
    (hc : ∀ n, c n ≠ 0) (hf : ∀ n, f n - c n • b n ∈ span K (b '' Iio n)) :
    LinearIndependent K f := by
  rw [← linearIndepOn_univ_iff, ← iUnion_Iio]
  exact linearIndepOn_iUnion_of_directed (Monotone.directed_le fun _ _ ↦ Iio_subset_Iio)
    fun N ↦ (linearIndepOn_Iio_of_sub_smul_mem_span (hb.linearIndepOn _)
      (fun n _ ↦ hc n) fun n _ ↦ hf n).1

/-- Placing `none` at `0` and `some k` at `k + 1` identifies `Option ℕ` with `ℕ`. -/
private def optionEquivNat : Option ℕ ≃ ℕ where
  toFun o := o.elim 0 (· + 1)
  invFun n := Nat.casesOn n none some
  left_inv o := by cases o <;> rfl
  right_inv n := by cases n <;> rfl

/-- A family indexed by `Option ℕ` is independent exactly when the same family indexed by `ℕ`,
with `none` placed at `0`, is. -/
theorem linearIndependent_option_elim_iff (x : V) (v : ℕ → V) :
    (LinearIndependent K fun o : Option ℕ ↦ o.elim x v) ↔
      LinearIndependent K fun n : ℕ ↦ (Nat.casesOn n x v : V) :=
  linearIndependent_equiv' optionEquivNat (funext fun o ↦ by cases o <;> rfl)

end Triangular

/-- **Rational shifts keep independence from `1`.** If `1, v₀, v₁, …` are linearly independent
over `ℚ` and each `wₖ` differs from `vₖ` by a rational number, then `1, w₀, w₁, …` are linearly
independent over `ℚ`. -/
theorem linearIndependent_option_elim_of_exists_rat {v w : ℕ → ℝ}
    (hv : LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 v)
    (hw : ∀ k, ∃ r : ℚ, w k = v k + r) :
    LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 w := by
  rw [linearIndependent_option_elim_iff] at hv ⊢
  refine linearIndependent_of_sub_smul_mem_span hv (c := fun _ ↦ (1 : ℚ)) (fun _ ↦ one_ne_zero)
    fun n ↦ ?_
  rcases n with _ | k
  · simp
  · obtain ⟨r, hr⟩ := hw k
    have h0 : (1 : ℝ) ∈ span ℚ ((fun n : ℕ ↦ (Nat.casesOn n 1 v : ℝ)) '' Iio (k + 1)) :=
      subset_span ⟨0, by simp, rfl⟩
    have h := smul_mem _ r h0
    simp only [Rat.smul_def, mul_one] at h
    simpa [hr] using h

namespace ErdosPrimeSeries

/-- The one-bit section is the rational number `3 / 2`: every odd prime has lowest bit one. -/
theorem bitSection_one : bitSection 1 = 3 / 2 := by
  rw [bitSection_eq_sum]
  norm_num [Real.primeBitCoordinate_zero]

/-- **The triangular identity.** Adding the bit of weight `2 ^ (k + 1)` adds `2 ^ k ρₖ₊₁`. -/
theorem bitSection_add_two_sub_bitSection_add_one (k : ℕ) :
    bitSection (k + 2) - bitSection (k + 1) = 2 ^ k * Real.primeBitCoordinate (k + 1) := by
  rw [bitSection_eq_sum, bitSection_eq_sum, show k + 2 = k + 1 + 1 from rfl,
    Finset.sum_range_succ _ (k + 1), pow_succ]
  ring

/-- Each section is a rational combination of the coordinates it uses. -/
theorem bitSection_mem_span (k : ℕ) :
    bitSection (k + 1) ∈ span ℚ (Real.primeBitCoordinate '' Iio (k + 1)) := by
  set W := span ℚ (Real.primeBitCoordinate '' Iio (k + 1))
  have hmem (j : ℕ) (hj : j < k + 1) : Real.primeBitCoordinate j ∈ W :=
    subset_span (mem_image_of_mem _ hj)
  have h1 : (1 : ℝ) ∈ W := Real.primeBitCoordinate_zero ▸ hmem 0 (by omega)
  have hsum : ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j * Real.primeBitCoordinate j ∈ W :=
    sum_mem fun j hj ↦ by
      have h := smul_mem _ ((2 : ℚ) ^ j) (hmem j (Finset.mem_range.1 hj))
      simpa [Rat.smul_def] using h
  have h := add_mem h1 (smul_mem _ (1 / 2 : ℚ) hsum)
  rw [Rat.smul_def] at h
  rw [bitSection_eq_sum]
  convert h using 2
  push_cast
  ring

/-- The constant `1` followed by the sections `S₂, S₃, …`, indexed by `ℕ`. -/
private noncomputable def sectionSeq (n : ℕ) : ℝ := Nat.casesOn n 1 fun k ↦ bitSection (k + 2)

/-- The diagonal coefficients of the change of basis from the coordinates to the sections. -/
private def sectionCoeff (n : ℕ) : ℚ := Nat.casesOn n 1 fun k ↦ 2 ^ k

private theorem sectionCoeff_ne_zero (n : ℕ) : sectionCoeff n ≠ 0 := by
  cases n <;> simp [sectionCoeff]

private theorem sectionSeq_sub_mem (n : ℕ) :
    sectionSeq n - sectionCoeff n • Real.primeBitCoordinate n ∈
      span ℚ (Real.primeBitCoordinate '' Iio n) := by
  rcases n with _ | k
  · simp [sectionSeq, sectionCoeff, Real.primeBitCoordinate_zero]
  · have h := bitSection_add_two_sub_bitSection_add_one k
    have he : sectionSeq (k + 1) - sectionCoeff (k + 1) • Real.primeBitCoordinate (k + 1) =
        bitSection (k + 1) := by
      simp only [sectionSeq, sectionCoeff, Rat.smul_def, Rat.cast_pow, Rat.cast_ofNat]
      linarith
    rw [he]
    exact bitSection_mem_span k

end ErdosPrimeSeries

open ErdosPrimeSeries in
/-- **Independence of the first sections**, under Shiu's theorem modulo `2 ^ k`: the numbers
`1, S₂, S₃, …, Sₖ` are linearly independent over `ℚ`. -/
theorem ShiuHypothesis.linearIndependent_bitSection {k : ℕ} (h : ShiuHypothesis (2 ^ k)) :
    LinearIndependent ℚ fun n : Fin k ↦
      if (n : ℕ) = 0 then 1 else ErdosPrimeSeries.bitSection (n + 1) := by
  let e : Fin k ≃ Iio k := Fin.equivSubtype
  have hb : LinearIndepOn ℚ Real.primeBitCoordinate (Iio k) :=
    (linearIndependent_equiv' e rfl).1 h.linearIndependent_primeBitCoordinate
  have hf := (linearIndepOn_Iio_of_sub_smul_mem_span hb (fun n _ ↦ sectionCoeff_ne_zero n)
    fun n _ ↦ sectionSeq_sub_mem n).1
  refine (linearIndependent_equiv' e (funext fun n ↦ ?_)).2 hf
  obtain ⟨_ | m, hm⟩ := n
  · rfl
  · change sectionSeq (m + 1) = if m + 1 = 0 then 1 else bitSection (m + 1 + 1)
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rfl

namespace ErdosPrimeSeries

/-- **Independence of the sections**, under Shiu's theorem modulo every `2 ^ k`: the numbers
`1, S₂, S₃, …` are linearly independent over `ℚ`. -/
theorem linearIndependent_bitSection (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 fun k ↦ bitSection (k + 2) :=
  (linearIndependent_option_elim_iff _ _).2 <|
    linearIndependent_of_sub_smul_mem_span (Real.linearIndependent_primeBitCoordinate h)
      sectionCoeff_ne_zero sectionSeq_sub_mem

/-- **No rational relation among the sections**, under Shiu's theorem modulo every `2 ^ k`: if
`a + ∑ₖ cₖ Sₖ₊₂ = 0` with rational `a` and `cₖ`, then `a` and every `cₖ` vanish. -/
theorem eq_zero_of_add_sum_mul_bitSection_eq_zero (h : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    {s : Finset ℕ} {a : ℚ} {c : ℕ → ℚ}
    (hs : (a : ℝ) + ∑ k ∈ s, (c k : ℝ) * bitSection (k + 2) = 0) :
    a = 0 ∧ ∀ k ∈ s, c k = 0 := by
  classical
  have hli := linearIndependent_iff'.1 (linearIndependent_bitSection h)
  set t : Finset (Option ℕ) := insert none (s.map Function.Embedding.some)
  let g : Option ℕ → ℚ := fun o ↦ o.elim a c
  have hnone : none ∉ s.map Function.Embedding.some := by simp
  have hsum : ∑ o ∈ t, g o • (o.elim 1 fun k ↦ bitSection (k + 2) : ℝ) = 0 := by
    rw [Finset.sum_insert hnone, Finset.sum_map]
    simpa [g, Rat.smul_def] using hs
  refine ⟨hli t g hsum none (Finset.mem_insert_self _ _), fun k hk ↦ hli t g hsum (some k) ?_⟩
  simp [t, hk]

end ErdosPrimeSeries

end RokickiConstant
