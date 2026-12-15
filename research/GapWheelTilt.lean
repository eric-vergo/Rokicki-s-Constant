/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelModelTargets

/-! # Collision cost of residue shifts for any finite odd prime wheel -/

open Finset
namespace RokickiConstant.GapCarry

private noncomputable def wheelFactor (j : ℕ) := 1 + 1/(2*((j:ℝ)+1))^3

private theorem product_bound (m : ℕ) (hm : 1 ≤ m) :
    (∏ j ∈ range m, wheelFactor j)*(1+1/(16*(m:ℝ)^2)) ≤ 153/128 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [wheelFactor]
  | succ n hn ih =>
    rw [prod_range_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_
      (prod_nonneg (fun _ _ ↦ by unfold wheelFactor; positivity))) ih
    have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn' : 0 < (n:ℝ) := by linarith
    unfold wheelFactor
    rw [Nat.cast_succ]
    field_simp
    ring_nf
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]

private theorem local_moments {p : ℕ} (hp : 2 < p) (z : Fin p) :
    (∀ y, 0 ≤ unitPairWeight z y) ∧ (∑ y, unitPairWeight z y) = 1 ∧
    (p:ℝ)*∑ y, (unitPairWeight z y)^2 = 1 + 1/((p:ℝ)-1)^3 := by
  have hx : 2 < (p:ℝ) := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)-1 := by linarith
  have ht (k : ℕ) : ∑ y, (unitPairWeight z y)^k =
      (1/((p:ℝ)-1))^k + ((p:ℝ)-1)*(((p:ℝ)-2)/((p:ℝ)-1)^2)^k := by
    rw [← add_sum_erase _ _ (mem_univ z)]
    have he (y : Fin p) (hy : y ∈ univ.erase z) :
        unitPairWeight z y ^ k = (((p:ℝ)-2)/((p:ℝ)-1)^2)^k := by
      simp [unitPairWeight,(mem_erase.mp hy).1]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ z),
      card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
    simp [unitPairWeight]
  refine ⟨fun y ↦ ?_,?_,?_⟩
  · unfold unitPairWeight
    have : 0 < (p:ℝ)-2 := by linarith
    split <;> positivity
  · have := ht 1
    simp only [pow_one] at this
    rw [this]
    field_simp
    ring
  · rw [ht 2]
    field_simp
    ring

theorem wheelTiltLaw_proof : wheelTiltLaw := by
  intro P hP z w
  have ht (p : P) := local_moments (hP _ p.property).2 (z p)
  refine ⟨fun y ↦ prod_nonneg fun p _ ↦ (ht p).1 _,?_,?_⟩
  · unfold w
    rw [← Fintype.prod_sum (fun p : P ↦ unitPairWeight (z p))]
    exact prod_eq_one fun p _ ↦ (ht p).2.1
  let f (p : P) := (p.val-3)/2
  have hf (p : P) : p.val = 2*(f p+1)+1 := by
    obtain ⟨hp,hg⟩ := hP _ p.property
    have ho := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := ho
    unfold f
    omega
  have hi : Function.Injective f := by
    intro i j he
    exact Subtype.ext ((hf i).trans (by rw [he,← hf j]))
  let S := univ.image f
  let m := S.sup id + 1
  have hs : S ⊆ range m := fun i h ↦ mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) h))
  unfold w
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun p : P ↦ fun y ↦ unitPairWeight (z p) y ^ 2),← prod_mul_distrib]
  calc
    _ = ∏ j ∈ S, wheelFactor j := by
      unfold S
      rw [prod_image hi.injOn]
      refine prod_congr rfl fun p _ ↦ ?_
      rw [(ht p).2.2,wheelFactor,hf p]
      push_cast
      ring
    _ ≤ ∏ j ∈ range m, wheelFactor j := prod_le_prod_of_subset_of_one_le₀ hs
      (by intros; unfold wheelFactor; positivity) (by intros; unfold wheelFactor; exact le_add_of_nonneg_right (by positivity))
    _ ≤ 153/128 := le_trans (le_mul_of_one_le_right (prod_nonneg fun _ _ ↦ by
      unfold wheelFactor; positivity) (le_add_of_nonneg_right (by positivity)))
      (product_bound m (Nat.succ_pos _))
    _ ≤ 6/5 := by norm_num

end RokickiConstant.GapCarry
