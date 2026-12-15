/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnLimitTargets

/-! # Translating the least offset to the origin -/

open Filter Topology Finset
namespace RokickiConstant.Angular

private theorem shift_limit (f : ℕ → ℝ) {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, f i) / n) atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, f (i+k)) / n) atTop (𝓝 L) := by
  have ht := ((h.comp (tendsto_add_atTop_nat k)).mul
    ((tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)).const_add 1)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (∑ i ∈ range k, f i))
  rw [add_zero,mul_one,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by positivity
  simp only [Function.comp_apply,Nat.cast_add]
  rw [Nat.add_comm n k, sum_range_add]
  simp_rw [Nat.add_comm k]
  field_simp
  ring

theorem include_translates {a : ℕ → ℝ} {J : Finset ℕ} (hj : J.Nonempty) {L : ℝ}
    (h : ∀ I : Finset ℕ, 0 ∈ I → I.card = J.card → productMean a I L) :
    productMean a J L := by
  let k := J.min' hj
  have hk (i : ℕ) (hi : i ∈ J) : k ≤ i := min'_le _ _ hi
  let I := J.image (· - k)
  have hi : 0 ∈ I := mem_image.mpr ⟨k, min'_mem _ _,Nat.sub_self _⟩
  have he : J = I.image (k + ·) := by
    ext i
    constructor
    · intro ha
      exact mem_image.mpr ⟨i-k,mem_image.mpr ⟨i,ha,rfl⟩,by have := hk i ha; omega⟩
    · intro ha
      obtain ⟨j,hj',rfl⟩ := mem_image.mp ha
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj'
      rwa [show k+(l-k)=l by have := hk l hl; omega]
  have hcard : I.card = J.card := by
    conv_rhs => rw [he]
    rw [card_image_of_injective _ (add_right_injective _)]
  have ht := shift_limit (fun n ↦ ∏ i ∈ I, a (n+i)) (h I hi hcard) k
  unfold productMean
  rw [he]
  simpa only [prod_image (Set.injOn_of_injective (add_right_injective k)),add_assoc] using ht

end RokickiConstant.Angular
