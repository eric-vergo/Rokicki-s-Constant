/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorParityBasics

/-! # Means and the nonnormality witness for the cyclic parity code -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

private theorem range_blocks (s n : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ range (s*n), f m) = ∑ a ∈ range s, ∑ m ∈ range n, f (s*m+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [Finset.sum_range_succ,sum_add_distrib]

variable {s : ℕ} {x : ℕ → Bit}

private theorem block_mean (hs : 0 < s) (hx : blockNormal s x) (I : Finset ℕ) :
    Tendsto (fun n ↦ bias (parityCode s x) I (s*n)) atTop
      (𝓝 ((∑ a ∈ range s, if residual s (shift I a) = ∅ then (1:ℝ) else 0) / s)) := by
  have ht (a : ℕ) : Tendsto (fun n : ℕ ↦ (∑ m ∈ range n,
      character (parityCode s x) I (s*m+a)) / n) atTop
      (𝓝 (if residual s (shift I a) = ∅ then (1:ℝ) else 0)) := by
    simp only [code_character hs]
    split
    · rename_i he
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [he,character,hn.ne']
    · exact hx _ (nonempty_iff_ne_empty.mpr ‹_›)
  have hu := (tendsto_finsetSum (range s) fun a _ ↦ ht a).div_const (s:ℝ)
  refine hu.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [bias,range_blocks s n,← sum_div,div_div,Nat.cast_mul]
  rw [mul_comm]

private theorem residual_range (hs : 0 < s) : residual s (shift (range s) 0) = ∅ := by
  have he : shift (range s) 0 = range s := by simp [DampedRace.shift]
  have hu : (range s).image (rotate s) = range s := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ (rotate_injective hs)).symm.le
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [rotate,Nat.div_eq_of_lt (mem_range.mp hi),zero_mul,zero_add]
    exact mem_range.mpr (Nat.mod_lt _ hs)
  rw [he,residual,hu]
  simp

theorem parity_not_normal (hs : 0 < s) (hx : blockNormal s x) : ¬ Normal (parityCode s x) := by
  intro h
  have h₀ := (normal_iff_bias _).mp h (range s) (nonempty_range_iff.mpr hs.ne')
  have h₁ : Tendsto (fun n ↦ s*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ Nat.le_mul_of_pos_left _ hs) tendsto_id
  have he := tendsto_nhds_unique (block_mean hs hx (range s)) (h₀.comp h₁)
  have hp : 0 < ∑ a ∈ range s, if residual s (shift (range s) a) = ∅ then (1:ℝ) else 0 := by
    apply sum_pos' (fun _ _ ↦ by split <;> norm_num)
    exact ⟨0,mem_range.mpr hs,by rw [ite_eq_left (residual_range hs)]; norm_num⟩
  exact (div_pos hp (show 0 < (s:ℝ) by positivity)).ne' he

theorem parity_bias_zero (hs : 0 < s) (hx : blockNormal s x) {I : Finset ℕ}
    (hi : ¬ s ∣ I.card) : Tendsto (bias (parityCode s x) I) atTop (𝓝 0) := by
  have he (a : ℕ) : residual s (shift I a) ≠ ∅ := by
    apply Nonempty.ne_empty
    apply residual_nonempty hs
    rwa [DampedRace.shift,card_image_of_injective _ (add_right_injective _)]
  have ht := block_mean hs hx I
  simp only [he,ite_false,sum_const_zero,zero_div] at ht
  have hd := ht.comp (Nat.tendsto_div_const_atTop hs.ne')
  let f := character (parityCode s x) I
  have hu := hd.abs.add (tendsto_const_div_atTop_nhds_zero_nat (s:ℝ))
  simp only [abs_zero,zero_add,Function.comp_apply] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [eventually_ge_atTop s] with N hn
  let K := s*(N/s)
  have hk : K ≤ N := Nat.mul_div_le N s
  have hb : |∑ j ∈ range (N-K), f (K+j)| ≤ s := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hr : N-K ≤ s := by
      have := Nat.lt_mul_div_succ N hs
      rw [Nat.mul_succ] at this
      unfold K
      omega
    simpa [f,abs_character] using (Nat.cast_le (α:=ℝ)).mpr hr
  have hk' : 0 < K := Nat.mul_pos hs (Nat.div_pos hn hs)
  rw [Real.norm_eq_abs,bias,bias,abs_div,abs_div,Nat.abs_cast,Nat.abs_cast]
  change |∑ m ∈ range N, f m| / N ≤ |∑ m ∈ range K, f m| / K + s / (N:ℝ)
  conv_lhs => lhs; arg 1; rw [← Nat.add_sub_of_le hk,sum_range_add]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add le_rfl hb)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (Nat.cast_le.mpr hk)) le_rfl

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.parity_not_normal
#print axioms RokickiConstant.PrimeXor.parity_bias_zero
