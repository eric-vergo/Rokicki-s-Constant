/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.BlockComplexity
import research.RecurrentPrimeWords
import research.BinaryWordRelationComplexity
import Mathlib.RingTheory.Localization.Module

/-! # Cross-base relations impose polynomial growth on binary factor complexity -/

open Real Finset Filter Topology

namespace RokickiConstant.CrossBase

/-- The conditional independence target uses the actual prime-word counts. -/
def SuperpolynomialPrimeWords : Prop :=
  ∀ C e : ℕ, ∃ L : ℕ, 0 < L ∧ C * L ^ e < primeBlockComplexity L

/-- Exact finite transfer at lengths L and kL from any integer affine relation. -/
def wordComplexityTransfer : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A B C : ℤ, B ≠ 0 →
    (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k) →
      ∃ M : ℕ, ∀ L, primeBlockComplexity (k * L) ≤ M * primeBlockComplexity L

/-- The short word, the index phase, and the two bounded integer carries determine
the whole binary word of length kL. -/
theorem primeBlockComplexity_mul_le_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) (L : ℕ) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    primeBlockComplexity (k * L) ≤ k * (2 * K + 1).toNat ^ 2 * primeBlockComplexity L := by
  apply card_mul_le_of_starts (d := rokickiDigit) rokickiDigit_le_one hk hB (by
    simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using hr) L (Set.range _) (Set.range _)
  rintro ⟨_, n, rfl⟩
  exact ⟨n, rfl, n / k, rfl⟩

/-- Number of length-L words recurring at arbitrarily late odd-prime starts. -/
noncomputable def recurrentPrimeBlockComplexity (L : ℕ) : ℕ :=
  Nat.card {w : Fin L → Fin 2 | ∃ᶠ n in atTop, primeBlock L n = w}

/-- The same finite transfer applies to recurrent words with the same constant. -/
theorem recurrentPrimeBlockComplexity_mul_le_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) (L : ℕ) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    recurrentPrimeBlockComplexity (k * L) ≤
      k * (2 * K + 1).toNat ^ 2 * recurrentPrimeBlockComplexity L := by
  apply card_mul_le_of_starts (d := rokickiDigit) rokickiDigit_le_one hk hB (by
    simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using hr) L _ _
  intro w
  obtain ⟨N, hN⟩ := BinarySeq.exists_range_suffix_eq_recurrentFactors
    (fun n ↦ primeBlock 1 n 0) L
  obtain ⟨n, hn, he⟩ := frequently_atTop.1 w.property (k * N)
  refine ⟨n, he, ?_⟩
  change primeBlock L (n / k) ∈ BinarySeq.recurrentFactors (fun j ↦ primeBlock 1 j 0) L
  rw [← hN]
  have hn' : N ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hn)
  refine ⟨n / k - N, funext fun i ↦ ?_⟩
  change primeBlock 1 (N + (n / k - N + i.val)) 0 = primeBlock 1 (n / k + i.val) 0
  congr 1
  omega

/-- The finite transfer factor is independent of the length and of the constant term. -/
theorem wordComplexityTransfer_proof : wordComplexityTransfer := by
  intro k hk A B C hB hr
  exact ⟨_, primeBlockComplexity_mul_le_of_relation hk hB hr⟩

/-- An affine relation with a nonzero binary coefficient bounds the factor complexity
of the original prime words by one polynomial. -/
theorem polynomial_primeBlockComplexity_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (h : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) :
    ∃ D e : ℕ, ∀ L : ℕ, 0 < L → primeBlockComplexity L ≤ D * L ^ e := by
  obtain ⟨M, hM⟩ := wordComplexityTransfer_proof k hk A B C hB h
  exact ⟨_, _, polynomial_bound_of_dilation (monotone_nat_of_le_succ fun n ↦
    (primeBlockComplexity_lt_succ n).le) hk hM⟩

private theorem linearIndependent_of_no_relation {k : ℕ} (hk : 2 ≤ k)
    (hnr : ∀ A B C : ℤ, B ≠ 0 →
      (A : ℝ) + B * rokickiConstant ≠ C * rokickiConstantBase (2 ^ k)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zsmul_eq_mul, mul_one] at hg
  have h1 : g 1 = 0 := by
    by_contra hn
    have hh : (g 0 : ℝ) + g 1 * rokickiConstant = (-(g 2) : ℤ) * rokickiConstantBase (2 ^ k) := by
      push_cast; linarith
    exact hnr _ _ _ hn hh
  rw [h1, Int.cast_zero, zero_mul, add_zero] at hg
  have h2 : g 2 = 0 := by
    by_contra hn
    apply irrational_rokickiConstantBase (b := 2 ^ k) (Nat.le_self_pow (by omega) _)
    refine ⟨-(g 0 : ℚ) / g 2, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hn : (g 2 : ℝ) ≠ 0)).2
    linarith
  have h0 : g 0 = 0 := by simpa [h2] using hg
  intro i
  fin_cases i <;> assumption

/-- Unbounded doubling ratios alone give independence at every fixed dilation k ≥ 2. -/
theorem linearIndependent_of_unbounded_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  apply linearIndependent_of_no_relation hk
  intro A B C hB hr
  obtain ⟨M, hM⟩ := wordComplexityTransfer_proof _ hk _ _ _ hB hr
  obtain ⟨L, hl⟩ := hc M
  have hmono := monotone_nat_of_le_succ fun n ↦ (primeBlockComplexity_lt_succ n).le
  exact (hM L).not_gt (hl.trans_le (hmono (Nat.mul_le_mul_right L hk)))

/-- Restricting a recurrent longer factor to its prefix covers all recurrent shorter factors. -/
theorem monotone_recurrentPrimeBlockComplexity : Monotone recurrentPrimeBlockComplexity := by
  intro L H hLH
  let R (l : ℕ) := {w : Fin l → Fin 2 | ∃ᶠ n in atTop, primeBlock l n = w}
  let restrict (w : Fin H → Fin 2) (i : Fin L) := w (Fin.castLE hLH i)
  let f (w : R H) : R L := ⟨restrict w.val, w.property.mono fun n he ↦
    show primeBlock L n = restrict w.val from congrArg restrict he⟩
  apply Nat.card_le_card_of_surjective f
  intro w
  obtain ⟨N, hN⟩ := BinarySeq.exists_range_suffix_eq_recurrentFactors
    (fun n ↦ primeBlock 1 n 0) H
  obtain ⟨n, hn, he⟩ := frequently_atTop.1 w.property N
  have hr : primeBlock H n ∈ BinarySeq.recurrentFactors (fun j ↦ primeBlock 1 j 0) H := by
    rw [← hN]
    refine ⟨n - N, funext fun i ↦ ?_⟩
    change primeBlock 1 (N + (n - N + i.val)) 0 = primeBlock 1 (n + i.val) 0
    congr 1
    omega
  exact ⟨⟨primeBlock H n, hr⟩, Subtype.ext he⟩

/-- An affine relation forces polynomial growth even for the recurrent-word counts. -/
theorem polynomial_bound_recurrentPrimeBlockComplexity_of_relation {k : ℕ} (hk : 2 ≤ k)
    {A B C : ℤ} (hB : B ≠ 0)
    (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) :
    ∃ D e : ℕ, ∀ L : ℕ, 0 < L → recurrentPrimeBlockComplexity L ≤ D * L ^ e :=
  ⟨_, _, polynomial_bound_of_dilation monotone_recurrentPrimeBlockComplexity hk
    (recurrentPrimeBlockComplexity_mul_le_of_relation hk hB hr)⟩

/-- Unbounded doubling of the recurrent prime words suffices for every k ≥ 2. -/
theorem linearIndependent_of_unbounded_recurrent_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ,
      M * recurrentPrimeBlockComplexity L < recurrentPrimeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  apply linearIndependent_of_no_relation hk
  intro A B C hB hr
  let K := |B| + |C| * (2 : ℤ) ^ k
  obtain ⟨L, hl⟩ := hc (k * (2 * K + 1).toNat ^ 2)
  have hM := recurrentPrimeBlockComplexity_mul_le_of_relation hk hB hr L
  exact hM.not_gt (hl.trans_le (monotone_recurrentPrimeBlockComplexity (Nat.mul_le_mul_right L hk)))

/-- Superpolynomial complexity forces unbounded doubling ratios. -/
theorem unbounded_doubling_of_superpolynomialPrimeWords (hc : SuperpolynomialPrimeWords) :
    ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L) := by
  intro M
  by_contra! h
  have hP := polynomial_bound_of_dilation (monotone_nat_of_le_succ fun n ↦
    (primeBlockComplexity_lt_succ n).le) (le_refl 2) h
  obtain ⟨L,hL,hl⟩ := hc _ M
  exact (hP L hL).not_gt hl

/-- Superpolynomial prime-word complexity would give rational linear independence
of one, the original binary constant and the base-2ᵏ reading. -/
theorem linearIndependent_of_superpolynomialPrimeWords {k : ℕ} (hk : 2 ≤ k)
    (hc : SuperpolynomialPrimeWords) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] :=
  linearIndependent_of_unbounded_doubling hk (unbounded_doubling_of_superpolynomialPrimeWords hc)

/-- Base-two normality would give the maximal prime-word complexity at every length. -/
theorem primeBlockComplexity_of_isNormal (h : rokickiConstant.IsNormal 2) (L : ℕ) :
    primeBlockComplexity L = 2 ^ L := by
  classical
  have hs : Function.Surjective (primeBlock L) := by
    intro w
    obtain ⟨n, hn⟩ := (isNormal_rokickiConstant_iff_isNormalSeq.mp h).exists_forall_eq
      (fun j ↦ (w j).val) (fun j ↦ (w j).isLt)
    exact ⟨n, funext fun j ↦ Fin.ext (hn j)⟩
  simp [primeBlockComplexity, Set.range_eq_univ.mpr hs, Nat.card_eq_fintype_card]

private theorem linearIndependent_digitSeries_of_real {k : ℕ}
    (hl : LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)]) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  let f : ℝ →ₗ[ℚ] ℂ := Complex.ofRealAm.toLinearMap.restrictScalars ℚ
  have hf : Function.Injective f := Complex.ofReal_injective
  have hm := hl.map' f (LinearMap.ker_eq_bot.mpr hf)
  convert hm using 1
  funext i
  fin_cases i
  · rfl
  · simpa [f, one_div, digitSeries_inv_natCast, rokickiConstantBase, rokickiConstant] using
      digitSeries_inv_natCast 2
  · simpa [f] using digitSeries_inv_natCast (2 ^ k)

/-- An exact statement about the complex generating function values F(1/2) and F(2⁻ᵏ). -/
theorem linearIndependent_digitSeries_of_unbounded_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  exact linearIndependent_digitSeries_of_real (linearIndependent_of_unbounded_doubling hk hc)

/-- Independence of the two series values and one from unbounded recurrent-word doubling. -/
theorem linearIndependent_digitSeries_of_unbounded_recurrent_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ,
      M * recurrentPrimeBlockComplexity L < recurrentPrimeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] :=
  linearIndependent_digitSeries_of_real (linearIndependent_of_unbounded_recurrent_doubling hk hc)

/-- The superpolynomial criterion for the actual complex series evaluations. -/
theorem linearIndependent_digitSeries_of_superpolynomialPrimeWords {k : ℕ} (hk : 2 ≤ k)
    (hc : SuperpolynomialPrimeWords) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] :=
  linearIndependent_digitSeries_of_unbounded_doubling hk
    (unbounded_doubling_of_superpolynomialPrimeWords hc)

/-- Binary normality of the original constant is a sufficient input for full rational
linear independence of the two series values and one. -/
theorem linearIndependent_digitSeries_of_isNormal {k : ℕ} (hk : 2 ≤ k)
    (h : rokickiConstant.IsNormal 2) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  apply linearIndependent_digitSeries_of_superpolynomialPrimeWords hk
  intro C e
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).const_mul (C : ℝ)
  simp only [mul_zero] at ht
  obtain ⟨L, hL, hl⟩ := ((eventually_ge_atTop 1).and (ht (gt_mem_nhds zero_lt_one))).exists
  refine ⟨L,hL,?_⟩
  change (C : ℝ) * ((L : ℝ) ^ e / 2 ^ L) < 1 at hl
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hl
  rw [primeBlockComplexity_of_isNormal h L]
  exact_mod_cast hl

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.linearIndependent_digitSeries_of_isNormal
#print axioms RokickiConstant.CrossBase.wordComplexityTransfer_proof
#print axioms RokickiConstant.CrossBase.linearIndependent_of_superpolynomialPrimeWords

#print axioms RokickiConstant.CrossBase.linearIndependent_digitSeries_of_unbounded_recurrent_doubling
