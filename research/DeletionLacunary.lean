/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionGrid
import RokickiConstant.General.ErrorDistribution

/-! # Dyadic truncations on a common sequence of rapidly growing positions -/

open Filter Topology Finset
namespace RokickiConstant.SparseDeletion

/-- The ratio between successive positions tends to infinity. -/
def rapid (t : ℕ → ℕ) : Prop :=
  StrictMono t ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop, D * (t k + 1) + k ≤ t (k + 1)

variable {t f : ℕ → ℕ}

/-- Include position n, where positions start at zero. -/
noncomputable def trunc (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  binaryTail f 0 - binaryTail f (n + 1) / 2 ^ (n + 1)

theorem trunc_grid (hf : ∀ i, f i ≤ 1) (n : ℕ) :
    ∃ z : ℤ, (2 : ℝ) ^ (n + 1) * trunc f n = z := by
  have he := two_pow_mul_binaryTail hf 0 (n + 1)
  rw [zero_add] at he
  refine ⟨(∑ i ∈ range (n + 1), f (0 + i) * 2 ^ (n + 1 - 1 - i) : ℕ), ?_⟩
  rw [trunc, mul_sub, he, mul_div_cancel₀ _ (by positivity), add_sub_cancel_right,
    Int.cast_natCast]

theorem trunc_gap (ht : rapid t) (hf : ∀ i, f i ≤ 1)
    (hs : ∀ i, i ∉ Set.range t → f i = 0) (k : ℕ) :
    trunc f (t k) = binaryTail f 0 - binaryTail f (t (k + 1)) / 2 ^ t (k + 1) := by
  let g := t (k + 1) - (t k + 1)
  have hg : t k + 1 + g = t (k + 1) := Nat.add_sub_of_le (ht.1 (Nat.lt_succ_self k))
  have he := two_pow_mul_binaryTail hf (t k + 1) g
  have hz (j : ℕ) (hj : j ∈ range g) : f (t k + 1 + j) = 0 := by
    apply hs
    rintro ⟨r, hr⟩
    have := mem_range.mp hj
    rcases le_or_gt r k with h | h
    · have := ht.1.monotone h
      omega
    · have := ht.1.monotone (show k + 1 ≤ r from h)
      omega
  rw [sum_eq_zero (fun j hj ↦ by rw [hz j hj, zero_mul]), Nat.cast_zero, zero_add, hg] at he
  rw [trunc, show (2 : ℝ) ^ t (k + 1) = 2 ^ (t k + 1) * 2 ^ g by rw [← pow_add, hg],
    ← he]
  field_simp

theorem trunc_step (ht : rapid t) (hf : ∀ i, f i ≤ 1)
    (hs : ∀ i, i ∉ Set.range t → f i = 0) (k : ℕ) :
    trunc f (t (k + 1)) - trunc f (t k) = (f (t (k + 1)) : ℝ) / 2 ^ (t (k + 1) + 1) := by
  rw [trunc_gap ht hf hs k, trunc, binaryTail_succ hf, pow_succ]
  field_simp
  ring

theorem trunc_fast (ht : rapid t) (hf : ∀ i, f i ≤ 1)
    (hs : ∀ i, i ∉ Set.range t → f i = 0) (D : ℕ) :
    Tendsto (fun k ↦ (2 : ℝ) ^ (D * (t k + 1)) * (trunc f (t k) - binaryTail f 0))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [ht.2 D] with k hk
  have h := binaryTail_mem_Icc hf (t (k + 1))
  rw [trunc_gap ht hf hs k, sub_right_comm, sub_self, zero_sub, mul_neg, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg h.1 (by positivity))), inv_pow, ← one_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_right_comm]
  exact (mul_le_of_le_one_right (by positivity) h.2).trans (by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk)

end RokickiConstant.SparseDeletion
