/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordShannonTargets
import research.GapSampleCost

/-! # A geometric information bound with one shared phase -/

open Finset Real
namespace RokickiConstant.GapCarry

private noncomputable def rankReference (M : ℝ) (n : ℕ) : ℝ :=
  exp (-((n:ℝ)+1)/M)/M

private theorem rankReference_sum {M : ℝ} (hm : 0 < M) (S : Finset ℕ) :
    ∑ n ∈ S, rankReference M n ≤ 1 := by
  let f (n : ℕ) := exp (-(n:ℝ)/M)
  let b := S.sup id + 1
  have hs : S ⊆ range b := fun _ h ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h))
  have ht (n : ℕ) (_ : n ∈ range b) : rankReference M n ≤ f n - f (n+1) := by
    rw [le_sub_iff_add_le]
    unfold rankReference f
    rw [Nat.cast_add,Nat.cast_one]
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (1/M))
      (exp_pos (-((n:ℝ)+1)/M)).le
    rwa [← exp_add,show -((n:ℝ)+1)/M+1/M = -n/M by ring,mul_add,mul_one,mul_one_div] at hu
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by unfold rankReference; positivity)).trans
    ((sum_le_sum ht).trans ?_)
  rw [sum_range_sub']
  exact (sub_le_self _ (exp_pos _).le).trans_eq (by simp [f])

theorem phase_code_bound {α : Type} [DecidableEq α] (Y : ℕ → α) {k t : ℕ} (ht : 0 < t)
    (r : ℕ → Fin k → ℕ) {I : Finset ℕ} {M : ℝ} (hm : 0 < M)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i%t = j%t → r i = r j → Y i = Y j) :
    sampleCost I Y ≤ I.card*log t +
      ∑ u : Fin k, ∑ i ∈ I, (log M + ((r i u:ℝ)+1)/M) := by
  let Z (i) := (i%t,r i)
  let q (z : ℕ × (Fin k → ℕ)) := (∏ u, rankReference M (z.2 u))/t
  let S := I.biUnion fun i ↦ univ.image (r i)
  let A := Fintype.piFinset fun _ : Fin k ↦ S
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hp (n : ℕ) : 0 < rankReference M n := by unfold rankReference; positivity
  have hq (z) : 0 < q z := div_pos (prod_pos fun _ _ ↦ hp _) ht'
  have hs : I.image Z ⊆ range t ×ˢ A := by
    intro z h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),
      Fintype.mem_piFinset.mpr fun u ↦ mem_biUnion.mpr
        ⟨i,hi,mem_image_of_mem _ (mem_univ u)⟩⟩
  have hv : ∑ z ∈ I.image Z, q z ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ ↦ (hq z).le)).trans ?_
    unfold q A
    rw [← sum_div,sum_product,div_le_iff₀ ht',one_mul]
    simp only [← Finset.sum_pow' S (rankReference M),sum_const,card_range,nsmul_eq_mul]
    exact mul_le_of_le_one_right ht'.le
      (pow_le_one₀ (sum_nonneg fun _ _ ↦ (hp _).le) (rankReference_sum hm S))
  refine (sampleCost_cross Y Z q (fun i hi j hj h ↦
    hd i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun z _ ↦ hq z) hv).trans_eq ?_
  have he (i) (_ : i ∈ I) : -log (q (Z i)) =
      log t + ∑ u, (log M + ((r i u:ℝ)+1)/M) := by
    unfold q Z
    rw [log_div (prod_pos (fun _ _ ↦ hp _)).ne' ht'.ne',log_prod (fun _ _ ↦ (hp _).ne'),
      neg_sub,sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    unfold rankReference
    rw [log_div (exp_pos _).ne' hm.ne',log_exp]
    ring
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]

end RokickiConstant.GapCarry
