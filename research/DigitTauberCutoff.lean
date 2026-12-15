/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTauberPolynomial

/-! # Continuous approximants to a sharp prefix cutoff -/

open Filter Topology Real Finset
namespace RokickiConstant.Tauber

noncomputable def cutoff (δ x : ℝ) : ℝ :=
  min 1 ((max x (exp (-1)) - exp (-1)) / (exp (δ-1) - exp (-1))) / max x (exp (-1))

theorem continuous_cutoff (δ : ℝ) (hδ : 0 < δ) : Continuous (cutoff δ) := by
  have hd : 0 < exp (δ-1) - exp (-1) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have hm (x : ℝ) : 0 < max x (exp (-1)) := lt_max_of_lt_right (exp_pos _)
  unfold cutoff
  fun_prop (disch := intros; first | exact (hm _).ne' | exact hd.ne')

private theorem cutoff_small {δ x : ℝ} (hx : x ≤ exp (-1)) : cutoff δ x = 0 := by
  simp [cutoff,max_eq_right hx]

private theorem cutoff_bounds {δ x : ℝ} (hδ : 0 < δ) :
    0 ≤ x * cutoff δ x ∧ x * cutoff δ x ≤ 1 := by
  by_cases hx : x ≤ exp (-1)
  · simp [cutoff_small hx]
  have hp := lt_of_not_ge hx
  have hx' := (exp_pos _).trans hp
  have hd : 0 < exp (δ-1) - exp (-1) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  rw [cutoff,max_eq_left hp.le,mul_div_cancel₀ _ hx'.ne']
  exact ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr hp.le) hd.le),min_le_left _ _⟩

private theorem cutoff_large {δ x : ℝ} (hδ : 0 < δ) (hx : exp (δ-1) ≤ x) :
    x * cutoff δ x = 1 := by
  have hd : 0 < exp (δ-1) - exp (-1) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have hp := (sub_pos.mp hd).trans_le hx
  have hx' := (exp_pos _).trans hp
  rw [cutoff,max_eq_left hp.le,mul_div_cancel₀ _ hx'.ne',min_eq_left]
  exact (le_div_iff₀ hd).mpr (by linarith)

noncomputable def mesh (N : ℕ) : ℝ := exp (-(1/(N:ℝ)))

private theorem test_zero (a : ℕ → ℝ) (δ : ℝ) {N i : ℕ} (hN : 0 < N) (hi : N ≤ i) :
    testTerm a (cutoff δ) (mesh N) i = 0 := by
  have h : mesh N ^ i ≤ exp (-1) := by
    rw [mesh,← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,mul_one_div]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hi)
  rw [testTerm,cutoff_small h,mul_zero]

private theorem test_exact (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) {N i : ℕ} (hN : 0 < N)
    (hi : (i:ℝ) ≤ (1-δ)*N) : testTerm a (cutoff δ) (mesh N) i = a i := by
  have h : exp (δ-1) ≤ mesh N ^ i := by
    rw [mesh,← exp_nat_mul,exp_le_exp,mul_neg,mul_one_div]
    linarith [(div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr hi]
  rw [testTerm,mul_assoc,cutoff_large hδ h,mul_one]

/-- The smeared sum differs from the sharp prefix by at most δN terms of size one. -/
theorem cutoff_error {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    {N : ℕ} (hN : 0 < N) :
    |(∑ i ∈ range N, a i) - ∑' i, testTerm a (cutoff δ) (mesh N) i| ≤ δ*N := by
  let M := ⌈(1-δ)*(N:ℝ)⌉₊
  have hM : M ≤ N := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  let b := testTerm a (cutoff δ) (mesh N)
  have hs : (∑' i, b i) = ∑ i ∈ range N, b i :=
    tsum_eq_sum (s := range N) (fun i hi ↦ test_zero _ _ hN (not_lt.mp (mt mem_range.mpr hi)))
  have he : (∑ i ∈ range M, a i) = ∑ i ∈ range M, b i := by
    apply sum_congr rfl
    intro i hi
    exact (test_exact _ hδ hN (Nat.lt_ceil.mp (mem_range.mp hi)).le).symm
  change |(∑ i ∈ range N, a i) - ∑' i, b i| ≤ _
  rw [hs, ← sum_range_add_sum_Ico a hM, ← sum_range_add_sum_Ico b hM, he,add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Ico M N, |a i-b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ico M N, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      have hb := cutoff_bounds (x := mesh N^i) hδ
      dsimp [b,testTerm]
      rw [mul_assoc, ← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (ha i)).trans
        (sub_le_self _ hb.1)
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hM]
      have hm : (1-δ)*(N:ℝ) ≤ M := Nat.le_ceil _
      linarith

end RokickiConstant.Tauber
