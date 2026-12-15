/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftJoin
import research.GapLiftChargeRate

/-! # Passing the exact prefix sums and edit charges through the joins -/

open Filter Finset Real
namespace RokickiConstant.GapModel

private theorem baseline_charge {M N : ℕ} (P : LiftPlan M N) {d : ℕ → ℕ} {i : ℕ}
    (hx : P.output d i ≠ primes i) (h : P.extra d i = 0) :
    step primes (i-1) ≤ P.cap i := by
  rw [LiftPlan.output,h,add_zero] at hx
  have hi : i-1+1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (fun he ↦ hx (P.early _ (by omega))))
  exact (P.sparse (i-1) (by rwa [hi])).trans (Nat.le_add_right ..)

private theorem local_charge {M N : ℕ} (P : LiftPlan M N) (he : P.L = criticalWidth)
    {d : ℕ → ℕ} {i : ℕ} (hx : P.output d i ≠ primes i) :
    charged P.cap i ∨ ∃ a, P.A ≤ a ∧ i = a + criticalWidth a - 1 ∧
      ∀ j ∈ Ico a i, P.output d j ≠ primes j → charged P.cap j := by
  by_cases h : P.extra d i = 0
  · exact Or.inl (Or.inl (baseline_charge P hx h))
  obtain ⟨k,rfl⟩ := P.extra_nonzero h
  by_cases hg : P.cap (P.edge k) < step primes (P.aim (P.edge k))
  · have ht : P.endpoint k = P.aim (P.edge k) := ite_eq_left hg
    refine Or.inr ⟨P.edge k,P.late_edge _,by rw [ht,LiftPlan.aim,he],?_⟩
    intro j hj hd
    have hj' := mem_Ico.mp hj
    refine Or.inl (baseline_charge P hd ?_)
    by_contra hn
    obtain ⟨l,hl⟩ := P.extra_nonzero hn
    have := P.ends k
    have heq := P.inside (j := k) (mem_Ico.mpr (by omega)) hl
    subst l
    omega
  have ht : P.endpoint k = P.edge k := ite_eq_right hg
  rw [ht]
  refine Or.inl (Or.inr ?_)
  unfold LiftPlan.aim at hg
  rwa [← he,← not_lt]

namespace LiftWheel
variable {M N : ℕ} (W : LiftWheel M N)

theorem block_structure (d : ℕ → ℕ) : blocks W.cap (W.output d) := by
  intro i hx
  rcases local_charge (W.active i) (W.stage _).width (d := d) (i := i) hx with
    h|⟨a,ha,he,hf⟩
  · exact Or.inl h
  refine Or.inr ⟨a,he,?_⟩
  intro j hj hv
  have hj' := mem_Ico.mp hj
  have hidx := W.at_stage (j := W.idx i) (ha.trans hj'.1) (hj'.2.trans (W.below_next i))
  unfold output active at hv
  rw [hidx] at hv
  have ht := hf j hj hv
  unfold charged cap active
  rw [hidx]
  exact ht

theorem at_cut (d : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ range (W.cut j), term (W.output d) i =
      ∑ i ∈ range (W.cut j), term (fun i ↦ W.base i + W.amp i*d i) i := by
  induction j with
  | zero =>
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h₁,h₂,h₃⟩ := W.early (mem_range.mp hi) d
    simp [term,h₁,h₂,h₃]
  | succ j ih =>
    have hl := (W.joins j).1.le
    change W.cut j ≤ W.cut (j+1) at hl
    rw [← sum_range_add_sum_Ico _ hl,
      ← sum_range_add_sum_Ico (term (fun i ↦ W.base i + W.amp i*d i)) hl,ih]
    congr 1
    let P := (W.stage j).plan
    obtain ⟨k,hk⟩ := (W.joins j).2.2
    have hb : W.cut j = P.edge 0 := rfl
    have hu : W.cut (j+1) = P.edge k := hk.symm
    calc
      _ = ∑ i ∈ Ico (W.cut j) (W.cut (j+1)), term (P.output d) i := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [term,output,active,W.at_stage (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]; rfl
      _ = ∑ i ∈ Ico (W.cut j) (W.cut (j+1)), term (fun i ↦ P.z i + P.amp i*d i) i := by
        rw [sum_Ico_eq_sub _ hl,sum_Ico_eq_sub _ hl,hb,hu,P.edge_sum,P.edge_sum]
      _ = _ := by
        refine sum_congr rfl fun i hi ↦ ?_
        simp only [term,base,amp,active]
        rw [W.at_stage (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]

end LiftWheel
end RokickiConstant.GapModel
