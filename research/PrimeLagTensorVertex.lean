/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorTargets
import research.PrimeLagBandRow

/-! # Local tensor norms for even and odd multiplicities -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {E : Type} {D : Finset E} {q : E → ℕ} {A : ℕ → Prop}

private theorem all_progressions {ι : Type} [Fintype ι] (h : Progression A)
    (P : ι → ℕ → Prop) (hp : ∀ i, Progression (P i)) :
    Progression (fun x ↦ A x ∧ ∀ i, P i x) := by
  suffices hh : ∀ s : Finset ι, Progression (fun x ↦ A x ∧ ∀ i ∈ s, P i x) by
    simpa using hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s _ ih =>
    simpa only [forall_mem_insert,and_assoc,and_left_comm,and_comm] using ih.and (hp i)

private theorem row_start (H a q : ℕ) (hq : Squarefree q) :
    |∑ x ∈ Ioc 0 H, if x ≡ a [MOD q] then turnRe x else 0| ≤ 6 := by
  let f (x : ℕ) := if x ≡ a [MOD q] then turnRe x else 0
  have hs := progressionTurnLaw_proof a H 1 q squarefree_one hq
  have he (x : ℕ) : (if 1 ∣ x ∧ q ∣ Nat.dist a x then turnRe x else 0) = f x := by
    simp only [one_dvd,true_and,dist_dvd,f]
    exact if_congr ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩ rfl rfl
  simp_rw [he] at hs
  change |∑ x ∈ Ioc 0 H, f x| ≤ 6
  by_cases ha : a ∈ Ioc 0 H
  · rw [← add_sum_erase _ _ ha]
    exact (abs_add_le ..).trans ((add_le_add (show |f a| ≤ 1 from by
      simpa [f,Nat.ModEq.refl] using turn_abs_le a) hs).trans_eq (by norm_num))
  rw [erase_eq_of_notMem ha] at hs
  exact hs.trans (by norm_num)

private theorem odd_row [DecidablePred A] (H t : ℕ) (ht : Odd t) (h : Progression A) :
    |∑ x ∈ Ioc 0 H, if A x then turnRe x ^ t else 0| ≤ 6 := by
  have hpow (x : ℕ) : turnRe x ^ t = turnRe x := by
    unfold turnRe
    split_ifs <;> simp [ht.neg_one_pow,show t ≠ 0 by obtain ⟨k,h⟩ := ht; omega]
  simp_rw [hpow]
  rcases h with h|⟨j,a,hj,ha⟩
  · simp [h]
  simp_rw [ha]
  exact row_start H a j hj

theorem residue_unique {m : ℕ} (hm : 0 < m) (x : ℕ) (s : Fin m) :
    x ≡ s.val [MOD m] ↔ s = ⟨x%m,Nat.mod_lt _ hm⟩ := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt s.isLt,Fin.ext_iff]
  exact eq_comm

private theorem vertex_l1 (hq : ∀ e ∈ D, Squarefree (q e)) (H t : ℕ) (A : ℕ → Prop) :
    ∑ s, |vertexSum D q H t A s| ≤ H := by
  unfold vertexSum
  refine (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs ..).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ Ioc 0 H, (1:ℝ)) (sum_le_sum fun x _ ↦ ?_) (by simp)
  let u (e : ↥D) : Fin (q e.val) := ⟨x % q e.val,Nat.mod_lt _
    (hq _ e.property).ne_zero.bot_lt⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · split
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (turn_abs_le _)
    simp
  intro s _ hn
  have ha : ¬ (A x ∧ ∀ e : ↥D, x ≡ (s e).val [MOD q e.val]) :=
    fun he ↦ hn (funext fun e ↦ (residue_unique (hq _ e.property).ne_zero.bot_lt _ _).mp
      (he.2 e))
  rw [if_neg ha,abs_zero]

theorem vertexLaw_proof : vertexLaw := by
  intro E D q hq H t _ A ha
  let f := vertexSum D q H t A
  have hl := vertex_l1 hq H t A
  by_cases ht : Odd t
  · rw [if_pos ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 6))
    rw [mul_sum]
    refine sum_le_sum fun s _ ↦ ?_
    have hb : |f s| ≤ 6 := odd_row H t ht
      (all_progressions ha _ (fun e : ↥D ↦ Progression.modEq (hq _ e.property) (s e).val))
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  rw [if_neg ht]
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) hl 2)
  rw [sq,mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (fun i _ ↦ abs_nonneg (f i)) (mem_univ s)) (abs_nonneg _)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.vertexLaw_proof
