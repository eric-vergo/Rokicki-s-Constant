/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModClusterTargets

/-! # Compression of monotone blocks by ordered quotient sequences -/

open Finset
namespace RokickiConstant.GapModel
namespace MovingMod

noncomputable def ordered (k : ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ range (k/8+1)).filter Monotone

theorem ordered_bound (k : ℕ) : ((ordered k).card:ℝ) ≤ (5/3:ℝ)^k := by
  let h := k/8
  let F (v : Fin k → ℕ) (i : Fin k) := v i + i.val
  have hf {v} (hv : v ∈ ordered k) : StrictMono (F v) := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt ((mem_filter.mp hv).2 hij.le) hij
  have ho : (ordered k).card ≤ (powersetCard k (range (k+h))).card := by
    apply card_le_card_of_injOn (fun v ↦ univ.image (F v))
    · intro v hv
      refine mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ (hf hv).injective,
        card_univ,Fintype.card_fin]⟩
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      have hi := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)
      apply mem_range.mpr
      unfold F h
      omega
    intro v hv w hw he
    have hr : Set.range (F v) = Set.range (F w) := by
      simpa using congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) he
    have ht := ((hf hv).range_inj_of_wellFoundedLT (hf hw)).mp hr
    exact funext fun i ↦ Nat.add_right_cancel (congrFun ht i)
  rw [card_powersetCard,card_range] at ho
  refine (Nat.cast_le.mpr ho).trans ?_
  have hb : (3:ℝ)^k * ((k+h).choose k:ℝ) ≤ 4^(k+h) := by
    convert single_le_sum (f := fun m ↦ (3:ℝ)^m * 1^(k+h-m) * ((k+h).choose m:ℝ))
      (fun m _ ↦ by positivity) (mem_range.mpr (show k < k+h+1 by omega)) using 1
    · simp
    · rw [← add_pow]; norm_num
  have hu : (4:ℝ)^h ≤ (5/4:ℝ)^k := calc
    _ ≤ ((5/4:ℝ)^8)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by unfold h; omega)
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  apply hb.trans
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 4^k)).trans_eq ?_
  rw [← mul_pow]; norm_num

end MovingMod

end RokickiConstant.GapModel
