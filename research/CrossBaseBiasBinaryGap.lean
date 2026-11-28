/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Diophantine
import research.CrossBaseBiasRunEnds
import research.CrossBaseBiasSeparation

/-! # Binary gaps for the run containing the first unused digit -/

open Real

namespace RokickiConstant.CrossBase

private theorem scaled_binary_difference {m : ℕ} {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < m, d j = rokickiDigit j) :
    (2:ℝ)^(m+1)*(binaryTail d 0-rokickiConstant) =
      d m - (rokickiDigit m : ℝ) + binaryTail d (m+1) - binaryTail rokickiDigit (m+1) := by
  have hh : (2:ℝ)^m * (binaryTail d 0 - rokickiConstant) =
      binaryTail d m - binaryTail rokickiDigit m := by
    simpa [expansionTail, binaryTail, rokickiConstant] using
      (common_prefix_scale (by decide : 2 ≤ 2) hd rokickiDigit_le_one hp)
  rw [pow_succ]
  linear_combination 2*hh - binaryTail_succ hd m + binaryTail_succ rokickiDigit_le_one m

/-- A first mismatch before depth N gives a binary separation controlled by the first
future return to the original digit, hence by the end of the run containing digit N. -/
theorem binary_gap_ge_runEnd {m N : ℕ} (hmN : m < N) {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < m, d j = rokickiDigit j) (hm : d m ≠ rokickiDigit m) :
    (1/2:ℝ)^(primeRunEnd N+1) ≤ |binaryTail d 0 - rokickiConstant| := by
  obtain ⟨j,hmj,hjR,hj⟩ := exists_matching_digit_le_runEnd hmN
  let t := j-(m+1)
  have ht : m+1+t=j := by dsimp [t]; omega
  have hh := scaled_binary_difference hd hp
  have hd' := binaryTail_mem_Icc hd (m+1)
  let A := binaryTail d 0 - rokickiConstant
  have hgap : 1/2^(t+1) ≤ (2:ℝ)^(m+1)*|A| := by
    rw [← abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) (m+1)), ← abs_mul]
    dsimp only [A]
    rw [hh]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one m) with he | he
    · have h := binaryTail_le_one_sub_one_div_two_pow rokickiDigit_le_one
        (show rokickiDigit (m+1+t) = 0 by rwa [ht,hj])
      have hd₁ : d m = 1 := by have := hd m; omega
      rw [he,hd₁,Nat.cast_zero,Nat.cast_one]
      exact le_trans (by linarith [hd'.1]) (le_abs_self _)
    · have h := one_div_two_pow_le_binaryTail rokickiDigit_le_one
        (show rokickiDigit (m+1+t) = 1 by rwa [ht,hj])
      have hd₀ : d m = 0 := by have := hd m; omega
      rw [he,hd₀,Nat.cast_zero,Nat.cast_one]
      exact le_trans (by linarith [hd'.2]) (neg_le_abs _)
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega : j+1 ≤ primeRunEnd N+1)).trans
  change (1/2:ℝ)^(j+1) ≤ |A|
  rw [show j+1=(t+1)+(m+1) by omega, pow_add,one_div_pow,one_div_pow,← div_eq_mul_one_div,
    div_le_iff₀ (by positivity),mul_comm]
  exact hgap

/-- A candidate on the opposite binary endpoint realizes a gap of at most 2^(-R)
whenever the next R-m-1 digits are opposite the original digit at m. -/
theorem exists_binary_boundary_candidate_with_tail {m R : ℕ} (hR : m < R)
    (hopp : ∀ j, m < j → j < R → rokickiDigit j ≠ rokickiDigit m) :
    ∃ d : ℕ → ℕ, (∀ j, d j ≤ 1) ∧ (∀ j < m, d j = rokickiDigit j) ∧
      d m ≠ rokickiDigit m ∧ (∀ j, d (m+1+j) = rokickiDigit m) ∧
      |binaryTail d 0-rokickiConstant| ≤ (1/2:ℝ)^R := by
  let d j := if j < m then rokickiDigit j else if j=m then 1-rokickiDigit m else rokickiDigit m
  have hd j : d j ≤ 1 := by
    simp only [d]; split <;> first | exact rokickiDigit_le_one j | split <;> first | omega | exact rokickiDigit_le_one m
  have hp j (hj:j<m) : d j = rokickiDigit j := by simp [d,hj]
  have hdm : d m = 1-rokickiDigit m := by simp [d]
  have htail (j : ℕ) : d (m+1+j) = rokickiDigit m := by
    simp [d,show ¬m+1+j<m by omega,show m+1+j≠m by omega]
  refine ⟨d,hd,hp,by rw [hdm]; have := rokickiDigit_le_one m; omega,htail,?_⟩
  let L := R-(m+1)
  have hL : R=L+(m+1) := by dsimp [L]; omega
  have he := scaled_binary_difference hd hp
  have ha : (2:ℝ)^(m+1)*|binaryTail d 0-rokickiConstant| ≤ 1/2^L := by
    rw [← abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) (m+1)),← abs_mul,he]
    have hT := binaryTail_mem_Icc rokickiDigit_le_one (m+1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one m) with h | h
    · have h₀ : binaryTail d (m+1)=0 := (binaryTail_eq_zero_iff hd).mpr fun j ↦ (htail j).trans h
      have h₁ (j) (hj : j<L) : rokickiDigit (m+1+j)=1 := by
        have := hopp (m+1+j) (by omega) (by omega)
        have := rokickiDigit_le_one (m+1+j)
        omega
      have hlow := one_sub_one_div_two_pow_le_binaryTail rokickiDigit_le_one h₁
      rw [hdm,h,h₀]; norm_num
      rw [abs_of_nonneg (by linarith [hT.2])]; simp only [one_div] at hlow; linarith
    · have h₁ : binaryTail d (m+1)=1 := (binaryTail_eq_one_iff hd).mpr fun j ↦ (htail j).trans h
      have h₀ (j) (hj : j<L) : rokickiDigit (m+1+j)=0 := by
        have := hopp (m+1+j) (by omega) (by omega)
        have := rokickiDigit_le_one (m+1+j)
        omega
      have hhi := binaryTail_le_one_div_two_pow rokickiDigit_le_one h₀
      rw [hdm,h,h₁]; norm_num
      simpa [abs_of_nonneg hT.1] using hhi
  rw [hL,pow_add,one_div_pow,one_div_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact ha

/-- The binary separation bound without recording the endpoint representation. -/
theorem exists_binary_boundary_candidate {m R : ℕ} (hR : m < R)
    (hopp : ∀ j, m < j → j < R → rokickiDigit j ≠ rokickiDigit m) :
    ∃ d : ℕ → ℕ, (∀ j, d j ≤ 1) ∧ (∀ j < m, d j = rokickiDigit j) ∧
      d m ≠ rokickiDigit m ∧ |binaryTail d 0-rokickiConstant| ≤ (1/2:ℝ)^R := by
  obtain ⟨d,hd,hp,hn,_,hg⟩ := exists_binary_boundary_candidate_with_tail hR hopp
  exact ⟨d,hd,hp,hn,hg⟩

end RokickiConstant.CrossBase
