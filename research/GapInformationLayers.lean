/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSampleCost

/-! # Integrating dyadic upper tails of the empirical information deficit -/

open Finset Real
namespace RokickiConstant.GapCarry

private theorem indicator_layers (L : ℕ) (y : ℝ) (h : y ≤ L) :
    y ≤ ∑ j ∈ range L, (if (j:ℝ) < y then (1:ℝ) else 0) := by
  induction L with
  | zero => simpa using h
  | succ L ih =>
    rw [Finset.sum_range_succ]
    by_cases hy : (L:ℝ) < y
    · rw [ite_eq_left hy,sum_congr rfl
        (g := fun _ ↦ (1:ℝ)) (fun j hj ↦ ite_eq_left
          ((Nat.cast_lt.mpr (mem_range.mp hj)).trans hy)),sum_const,card_range,nsmul_eq_mul,mul_one]
      simpa using h
    · rw [ite_eq_right hy,add_zero]
      exact ih (not_lt.mp hy)

/-- Control of the total positive tail via only finite sums. -/
theorem layer_sum {I : Finset ℕ} {f : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ j : ℕ, ((I.filter fun i ↦ (j:ℝ) < f i).card:ℝ) ≤ A/2^j) :
    ∑ i ∈ I, f i ≤ 2*A := by
  obtain ⟨B,hB⟩ := (I.finite_toSet.image f).bddAbove
  obtain ⟨L,hL⟩ := exists_nat_gt B
  have ht (i) (hi : i ∈ I) := indicator_layers L (f i)
    ((hB (Set.mem_image_of_mem f hi)).trans hL.le)
  refine (sum_le_sum ht).trans ?_
  rw [sum_comm]
  let g (j : ℕ) := 2*A/2^j
  have hb (j : ℕ) (_ : j ∈ range L) :
      ∑ i ∈ I, (if (j:ℝ) < f i then (1:ℝ) else 0) ≤ g j - g (j+1) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine (h j).trans_eq ?_
    unfold g
    rw [pow_succ]
    field_simp
    ring
  refine (sum_le_sum hb).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold g; positivity)).trans_eq (by simp [g])

variable {α : Type} [DecidableEq α]

private theorem high_atoms {I : Finset ℕ} {Y : ℕ → α} {z : ℝ}
    (_hz : 0 < z) :
    (((I.image Y).filter fun t ↦ z < observedMass I Y t).card:ℝ)*z ≤ 1 := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ ht ↦ (mem_filter.mp ht).2.le)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ observedMass_nonneg ..)).trans (observedMass_sum I Y))

theorem entropy_of_scales {I : Finset ℕ} {Y : ℕ → α} {N x C : ℝ} {D : ℕ}
    (hn : 0 ≤ N) (hx : 0 < x) (hc : 0 < C)
    (h : ∀ u : ℝ, 1 ≤ u → ∀ S : Finset α, ∀ J ⊆ I, (∀ i ∈ J, Y i ∈ S) →
      (J.card:ℝ) ≤ N/u + S.card * (C*u^D*N) / x) :
    I.card * (log x - log C) - 4*N*((D+1)*log 2) ≤ sampleCost I Y := by
  let b := ((D:ℝ)+1)*log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 < b := by unfold b; positivity
  let p := observedMass I Y
  let f i := (log x - log C + log (p (Y i))) / b
  have ht (j : ℕ) :
      ((I.filter fun i ↦ (j:ℝ) < f i).card:ℝ) ≤ 2*N/2^j := by
    let u : ℝ := 2^j
    let z := C*u^(D+1)/x
    have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
    have hu' := zero_lt_one.trans_le hu
    have hz : 0 < z := by unfold z; positivity
    let S := (I.image Y).filter fun t ↦ z < p t
    let J := I.filter fun i ↦ (j:ℝ) < f i
    have hs (i) (hi : i ∈ J) : Y i ∈ S := by
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      have he := mem_image_of_mem Y hi
      have hp : 0 < p (Y i) := observedMass_pos he
      refine mem_filter.mpr ⟨he,(log_lt_log_iff hz hp).mp ?_⟩
      unfold f b at hf
      unfold z u
      rw [log_div (by positivity) hx.ne',log_mul hc.ne' (by positivity),
        log_pow,log_pow,Nat.cast_add,Nat.cast_one]
      unfold b at hb
      linarith only [(lt_div_iff₀ hb).mp hf]
    refine (h u hu S J (filter_subset _ _) hs).trans ?_
    have hw : (S.card:ℝ)*z ≤ 1 := high_atoms hz
    have hv := mul_le_mul_of_nonneg_right hw (div_nonneg hn hu'.le)
    change N/u + S.card * (C*u^D*N)/x ≤ 2*N/u
    unfold z at hv
    rw [pow_succ] at hv
    field_simp at hv ⊢
    linarith only [hv]
  have hl := layer_sum (show 0 ≤ 2*N by positivity) ht
  unfold f at hl
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,div_le_iff₀ hb] at hl
  rw [sampleCost_eq,sum_neg_distrib]
  unfold b p at hl
  linarith only [hl]

end RokickiConstant.GapCarry
