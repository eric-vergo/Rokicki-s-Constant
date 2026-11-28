/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FoldedErrorDistribution
import research.GapWordNormality
import RokickiConstant.General.Diophantine

/-! # The folded binary tails characterize normality -/

open Filter Finset Topology Real
open RokickiConstant.GapWords

namespace RokickiConstant.CrossBase

private theorem folded_uniform_of_normal {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1) (h : IsNormalSeq 2 d) :
    UnitUniform (foldedTail d) := by
  classical
  have h1 := h.binaryTail_lt_one hd
  have hu := (isUniformlyDistributedModOne_binaryTail_iff hd h1).mpr h
  have hh := (isUniformlyDistributedModOne_iff_of_mem_Ico
    (fun n ↦ ⟨(binaryTail_mem_Icc hd n).1,h1 n⟩)).mp hu
  have hf : UnitUniform (binaryTail d) := fun t ht ht' ↦ hh t ht.le ht'.le
  intro t ht ht'
  let P := fun n ↦ binaryTail d n ∈ Set.Icc (t/2) (1-t/2)
  have hP := hf.closedInterval (show 0 ≤ t/2 by linarith)
    (show t/2 ≤ 1-t/2 by linarith) (show 1-t/2 ≤ 1 by linarith)
  have H : ∀ n, foldedTail d n < t ↔ ¬ P n := by
    intro n
    dsimp [foldedTail,P,Set.mem_Icc]
    rcases le_total (binaryTail d n) (1-binaryTail d n) with h | h
    · rw [min_eq_left h]; constructor <;> intro hh <;> grind
    · rw [min_eq_right h]; constructor <;> intro hh <;> grind
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hP
  rw [show 1-((1-t/2)-t/2) = t by ring] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have he := card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at he
  have hz : (N:ℝ) ≠ 0 := by positivity
  change 1-frequency P N = frequency (fun n ↦ foldedTail d n < t) N
  rw [show (fun n ↦ foldedTail d n < t) = (fun n ↦ ¬ P n) from funext fun n ↦ propext (H n)]
  unfold frequency
  apply (eq_div_iff hz).mpr
  rw [sub_mul,div_mul_cancel₀ _ hz,one_mul]
  apply sub_eq_iff_eq_add.mpr
  norm_cast
  have hcard : N = ((range N).filter fun n ↦ ¬ P n).card + ((range N).filter P).card := by omega
  convert hcard using 1
  congr!

private theorem folded_mem {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1) (n : ℕ) :
    foldedTail d n ∈ Set.Icc 0 1 := by
  have h := binaryTail_mem_Icc hd n
  dsimp [foldedTail,Set.mem_Icc]
  rcases le_total (binaryTail d n) (1-binaryTail d n) with H | H
  · rw [min_eq_left H]; constructor <;> linarith [h.1,h.2]
  · rw [min_eq_right H]; constructor <;> linarith [h.1,h.2]

private theorem folded_near_of_block {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1) {n m K : ℕ}
    (hw : ∀ i < K, d (n + i) = d (m + i)) :
    |foldedTail d n-foldedTail d m| ≤ 2/2^K := by
  have HH (a b : ℕ) (hab : a ≤ b) (H : ∀ i < K, d (a+i) = d (b+i)) :
      |binaryTail d a-binaryTail d b| ≤ 1/2^K := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hab
    apply abs_binaryTail_sub_binaryTail_add_le hd
    intro i hi
    simpa only [Nat.add_right_comm a i p] using (H i hi).symm
  have hx : |binaryTail d n-binaryTail d m| ≤ 1/2^K := by
    rcases le_total n m with H | H
    · exact HH n m H hw
    · rw [abs_sub_comm]; exact HH m n H (fun i hi ↦ (hw i hi).symm)
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [abs_le]
  unfold foldedTail
  have hscale : (2:ℝ)/2^K = 2*(1/2^K) := by ring
  rw [hscale]
  rcases le_total (binaryTail d n) (1-binaryTail d n) with H | H <;>
    rcases le_total (binaryTail d m) (1-binaryTail d m) with J | J <;>
    simp only [min_def] <;> split_ifs <;> constructor <;> linarith

/-- Uniform folded tails imply uniform source words. A length-K word lies in a binary
interval of width two to the minus K. Folding stretches its image by at most two.
Uniformity bounds each long-word frequency and the finite block variance estimate
then recovers every shorter word frequency. -/
private theorem normal_of_folded_uniform {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1)
    (h : UnitUniform (foldedTail d)) : IsNormalSeq 2 d := by
  classical
  let f := fun n ↦ (d n : Bit)
  have hf : ∀ n, (f n).val = d n := fun n ↦ by
    simp [f,ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd n))]
  have he : (fun n ↦ (f n).val) = d := funext hf
  rw [← he,← normal_iff_isNormalSeq]
  apply normal_of_eventual_domination (by norm_num : (0:ℝ) < 5)
  intro K _
  rw [Filter.eventually_all]
  intro w
  by_cases hw : ∃ m, block f K m = w
  · obtain ⟨m,hm⟩ := hw
    let z := foldedTail d m
    let r := (2:ℝ)/2^K
    let a := max 0 (z-r)
    let b := min 1 (z+r)
    have hz := folded_mem hd m
    have hr : 0 < r := by dsimp [r]; positivity
    have haz : a ≤ z := max_le hz.1 (by linarith)
    have hzb : z ≤ b := le_min hz.2 (by linarith)
    have HI := h.closedInterval (le_max_left 0 _) (haz.trans hzb) (min_le_left 1 _)
    have hwidth : b-a < 5/2^K := by
      have h₁ : z-r ≤ a := le_max_right _ _
      have h₂ : b ≤ z+r := min_le_right _ _
      have hp : (0:ℝ) < 1/2^K := by positivity
      dsimp only [r] at *
      simp only [div_eq_mul_inv] at h₁ h₂ hp ⊢
      linarith
    filter_upwards [HI.eventually_lt_const hwidth] with N hN
    apply le_trans _ hN.le
    rw [show (count f w N : ℝ)/N = frequency (fun n ↦ block f K n = w) N by
      unfold count frequency
      congr 4]
    apply frequency_mono
    intro n hn
    have H := folded_near_of_block hd (n := n) (m := m) (K := K) (fun i hi ↦ by
      have hi' := congrArg (fun v : Word K ↦ (v ⟨i,hi⟩).val) (hn.trans hm.symm)
      simpa only [block,hf] using hi')
    have H' := abs_le.mp H
    exact ⟨max_le (folded_mem hd n).1 (by dsimp [r,z]; linarith [H'.1]),
      le_min (folded_mem hd n).2 (by dsimp [r,z]; linarith [H'.2])⟩
  · refine .of_forall fun N ↦ ?_
    have he : (range N).filter (fun n ↦ block f K n = w) = ∅ :=
      filter_eq_empty_iff.mpr fun n _ hn ↦ hw ⟨n,hn⟩
    simp only [count,he,card_empty,Nat.cast_zero,zero_div]
    positivity

/-- The generic equivalence holds for every binary stream, including dyadic endpoints. -/
theorem foldedTailNormalityLaw_proof : foldedTailNormalityLaw :=
  fun _ hd ↦ ⟨normal_of_folded_uniform hd,folded_uniform_of_normal hd⟩

#print axioms foldedTailNormalityLaw_proof

end RokickiConstant.CrossBase
