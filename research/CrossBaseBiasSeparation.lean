/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasDecodingTargets

/-! # Separation at the first differing digit of two bias readings -/

open Real Finset

namespace RokickiConstant.CrossBase

/-- After a common prefix, multiplying the difference by the appropriate radix power
removes that prefix exactly. -/
theorem common_prefix_scale {b m : ℕ} {f g : ℕ → ℕ} (hb : 2 ≤ b)
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (hp : ∀ j < m, f j = g j) :
    (b : ℝ)^m * (expansionTail b f 0 - expansionTail b g 0) =
      expansionTail b f m - expansionTail b g m := by
  have h₁ := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hf j).trans_lt (by omega : 1 < b)) m
  have h₂ := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hg j).trans_lt (by omega : 1 < b)) m
  have hs : (∑ k ∈ range m, (f k : ℝ) * b ^ (m-1-k)) =
      ∑ k ∈ range m, (g k : ℝ) * b ^ (m-1-k) :=
    sum_congr rfl fun k hk ↦ by rw [hp k (mem_range.mp hk)]
  rw [expansionTail_zero, expansionTail_zero, mul_sub]
  linarith [h₁,h₂,hs]

/-- Two binary words with a common length-m prefix have sparse readings within one
unit of the last retained base-b place. -/
theorem sparse_prefix_error {b m : ℕ} {f g : ℕ → ℕ} (hb : 2 ≤ b)
    (hf : ∀ j, f j ≤ 1) (hg : ∀ j, g j ≤ 1) (hp : ∀ j < m, f j = g j) :
    |expansionTail b f 0 - expansionTail b g 0| ≤ (1 / (b : ℝ))^m := by
  have h := congrArg abs (common_prefix_scale hb hf hg hp)
  have hF := expansionTail_mem_Icc hb (fun j ↦ (hf j).trans_lt (by omega : 1 < b)) m
  have hG := expansionTail_mem_Icc hb (fun j ↦ (hg j).trans_lt (by omega : 1 < b)) m
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^m)] at h
  rw [one_div_pow, le_div_iff₀ (by positivity : 0 < (b : ℝ)^m), mul_comm, h, abs_le]
  exact ⟨by linarith [hF.1,hG.2], by linarith [hF.2,hG.1]⟩

/-- Opposite binary choices straddle one grid point, including either endpoint. -/
theorem dyadic_between_first_difference {m : ℕ} {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (hp : ∀ j < m, d j = rokickiDigit j) (hm : d m ≠ rokickiDigit m) :
    ∃ a : ℤ, |rokickiConstant - a / 2 ^ (m+1)| ≤ |binaryTail d 0 - rokickiConstant| := by
  let P := ∑ j ∈ range m, d j * 2^(m-1-j)
  have hs : P = ∑ j ∈ range m, rokickiDigit j * 2^(m-1-j) :=
    sum_congr rfl fun j hj ↦ by rw [hp j (mem_range.mp hj)]
  have h₁ := two_pow_mul_tsum_eq hd m
  have h₂ := two_pow_mul_tsum_eq rokickiDigit_le_one m
  rw [← binaryTail_zero] at h₁
  rw [← rokickiConstant, ← hs] at h₂
  change 2^m * binaryTail d 0 = (P : ℝ) + _ at h₁
  have ht₁ := binaryTail_succ hd m
  have ht₂ := binaryTail_succ rokickiDigit_le_one m
  have hd' := binaryTail_mem_Icc hd (m+1)
  have hf' := binaryTail_mem_Icc rokickiDigit_le_one (m+1)
  refine ⟨(2*P+1 : ℕ), ?_⟩
  push_cast
  let Q := (2*(P:ℝ)+1) / 2^(m+1)
  have hpow : (0 : ℝ) < 2^(m+1) := by positivity
  have hcmp {x t : ℝ} {e : ℕ} (hx : 2^m * x = (P:ℝ) + t)
      (ht : 2*t - e ∈ Set.Icc (0:ℝ) 1) :
      (e=0 → x ≤ Q) ∧ (e=1 → Q ≤ x) := by
    constructor <;> rintro rfl
    · apply (le_div_iff₀ hpow).mpr
      rw [pow_succ]
      norm_num at ht
      nlinarith only [hx,ht.2]
    · apply (div_le_iff₀ hpow).mpr
      rw [pow_succ]
      norm_num at ht
      nlinarith only [hx,ht.1]
  rw [ht₁] at hd'
  rw [ht₂] at hf'
  have hc := hcmp h₁ hd'
  have hf := hcmp h₂ hf'
  change |rokickiConstant-Q| ≤ |binaryTail d 0-rokickiConstant|
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd m) with he | he
  · have h := (hc.1 he).trans (hf.2 (by have := rokickiDigit_le_one m; omega))
    rw [abs_of_nonneg (sub_nonneg.mpr (hf.2 (by have := rokickiDigit_le_one m; omega))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hc.1 he]
  · have h := (hf.1 (by have := rokickiDigit_le_one m; omega)).trans (hc.2 he)
    rw [abs_of_nonpos (sub_nonpos.mpr (hf.1 (by have := rokickiDigit_le_one m; omega))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hc.2 he]

/-- If the first differing bit is at zero-based index m, a genuine (m+1)-bit dyadic
boundary lies within the bias discrepancy plus the geometric sparse ambiguity. -/
theorem dyadic_error_le_bias_error {b m : ℕ} (hb : 3 ≤ b) {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (hp : ∀ j < m, d j = rokickiDigit j) (hm : d m ≠ rokickiDigit m) :
    ∃ a : ℤ, |rokickiConstant - a / 2^(m+1)| ≤
      |streamBias b d - distinctFailureBias b| + (b : ℝ) / 2 * (1 / (b : ℝ))^m := by
  obtain ⟨a, ha⟩ := dyadic_between_first_difference hd hp hm
  refine ⟨a, ha.trans ?_⟩
  have hy := sparse_prefix_error (b := b) (by omega) hd rokickiDigit_le_one hp
  rw [show expansionTail b rokickiDigit 0 = rokickiConstantBase b from expansionTail_zero] at hy
  let c := 2*((b:ℝ)-1)/(b-2:ℝ)
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 1 ≤ c := (le_div_iff₀ (by linarith)).mpr (by linarith)
  let x := binaryTail d 0 - rokickiConstant
  let y := expansionTail b d 0 - rokickiConstantBase b
  have he : streamBias b d - distinctFailureBias b = c*(x-(b:ℝ)/2*y) := by
    unfold streamBias distinctFailureBias
    dsimp only [c,x,y]; ring
  rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
  have hx : |x| ≤ |x - (b:ℝ)/2*y| + (b:ℝ)/2*|y| := by
    have h := abs_add_le (x-(b:ℝ)/2*y) ((b:ℝ)/2*y)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)/2)] at h
    exact h
  exact hx.trans (add_le_add (le_mul_of_one_le_left (abs_nonneg _) hc)
    (mul_le_mul_of_nonneg_left hy (by positivity)))

/-- The contribution of the first bit cancels identically. This includes the actual
prime stream paired with the stream obtained by flipping only its first bit. -/
theorem streamBias_eq_of_tail_eq {b : ℕ} (hb : 2 ≤ b) {d w : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (hw : ∀ j, w j ≤ 1) (he : ∀ j, d (j+1) = w (j+1)) :
    streamBias b d = streamBias b w := by
  have h₁ : binaryTail d 1 = binaryTail w 1 := by
    unfold binaryTail
    apply tsum_congr
    intro j
    rw [Nat.add_comm 1 j, he]
  have h₂ : expansionTail b d 1 = expansionTail b w 1 := by
    unfold expansionTail
    apply tsum_congr
    intro j
    rw [Nat.add_comm 1 j, he]
  rw [binaryTail_succ hd 0, binaryTail_succ hw 0] at h₁
  rw [expansionTail_succ hb (fun j ↦ (hd j).trans_lt (by omega : 1 < b)) 0,
    expansionTail_succ hb (fun j ↦ (hw j).trans_lt (by omega : 1 < b)) 0] at h₂
  unfold streamBias
  congr 1
  linarith

end RokickiConstant.CrossBase
