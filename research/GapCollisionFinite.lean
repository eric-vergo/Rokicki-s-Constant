/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCollisionClass
import research.GapCarryMean

/-! # Finite phase-conditioned integer tail collision inequality -/

open Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

open Classical in
theorem collision_shift_bound {N t : ℕ} (hn : 0 < N) (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    (hp : ∀ i ≥ N, ∀ j ≥ N, i%t = j%t → ⌊gapTail i⌋₊%2 = ⌊gapTail j⌋₊%2) (z : ℕ) :
    16*x*N - 8*(∑ i ∈ Ico N (2*N), gapTail i) - 16*N + 16*z*N -
      8*(3*x+2*z)*((Ico N (2*N)).filter fun i ↦ gapTail i ≤ 2*z).card ≤
      9*x^2*N*phaseCollision N t := by
  let I := Ico N (2*N)
  let J (r) := I.filter fun i ↦ i%t = r
  let Y (i) := ⌊gapTail i⌋₊
  let w (i) := shiftedTent x z (Y i/2)
  have hc : I.card = N := by rw [Nat.card_Ico]; omega
  have hm : Set.MapsTo (fun i ↦ i%t) I (range t) :=
    fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ ht)
  have ha (r : ℕ) (_ : r ∈ range t) :
      8*(∑ i ∈ J r, w i) ≤ 9*x^2*classCollision (J r) Y + (16+8*x)*(J r).card := by
    refine collision_class_bound _ _ ?_ _ hx
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact hp i (mem_Ico.mp hi).1 j (mem_Ico.mp hj).1 (he.trans hf.symm)
  have hs := sum_le_sum ha
  have hJ : ∑ r ∈ range t, ((J r).card:ℝ) = N := by
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise hm,hc]
  have hw : ∑ r ∈ range t, ∑ i ∈ J r, w i = ∑ i ∈ I, w i :=
    sum_fiberwise_of_maps_to hm w
  have ht' : ∑ r ∈ range t, classCollision (J r) Y = N*phaseCollision N t := by
    unfold phaseCollision
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [← mul_sum,hw,sum_add_distrib,← mul_sum,← mul_sum,hJ,ht'] at hs
  have he : ∑ i ∈ I, (3*x + 2*z - gapTail i -
      (if gapTail i ≤ 2*z then 3*x+2*z else 0)) ≤ ∑ i ∈ I, w i :=
    sum_le_sum fun i _ ↦ shiftedTent_lower z (gapTail_positive i).le x
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,sum_const,sum_const,hc,
    nsmul_eq_mul,nsmul_eq_mul] at he
  unfold I at he hs
  linarith

theorem phaseCollisionFinite_proof : phaseCollisionFinite := by
  intro N t hn ht x hx hp
  have h := collision_shift_bound hn ht hx hp 0
  have hz : ((Ico N (2*N)).filter fun i ↦ gapTail i ≤ (0:ℝ)) = ∅ :=
    filter_eq_empty_iff.mpr fun i _ ↦ not_le.mpr (gapTail_positive i)
  simpa [hz] using h

end RokickiConstant.GapCarry
