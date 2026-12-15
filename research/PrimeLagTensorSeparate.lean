/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorComplete

/-! # Impose distinctness by adding a prime larger than the window -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {m : ℕ}

private noncomputable def merge (q : Edge m → ℕ) (e : Edge m) (p : ℕ) (z : Edge m) :=
  if z = e then (q z).lcm p else q z

private theorem merge_iff {p H : ℕ} (hp : H < p) {x : Fin m → ℕ} (hx : x ∈ assignments m H)
    (q : Edge m → ℕ) (e : Edge m) :
    (∀ z : Edge m, x z.val.1 ≡ x z.val.2 [MOD merge q e p z]) ↔
      (∀ z : Edge m, x z.val.1 ≡ x z.val.2 [MOD q z]) ∧ x e.val.1 = x e.val.2 := by
  have hs (i : Fin m) := (mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)).2.trans_lt hp
  constructor
  · intro h
    have hm := h e
    rw [merge,if_pos rfl] at hm
    refine ⟨fun z ↦ (h z).of_dvd ?_,(hm.of_dvd (Nat.dvd_lcm_right ..)).eq_of_lt_of_lt
      (hs _) (hs _)⟩
    unfold merge
    split
    · exact Nat.dvd_lcm_left ..
    exact dvd_refl _
  rintro ⟨h,he⟩ z
  by_cases hz : z = e
  · subst z; rw [he]
  rw [merge,if_neg hz]
  exact h z

private theorem separate_insert {H p : ℕ} (hp : H < p) (A : Fin m → ℕ → Prop)
    (t : Fin m → ℕ) (q : Edge m → ℕ) (e : Edge m) (S : Finset (Edge m)) :
    separatedMoment H A t q (insert e S) = separatedMoment H A t q S -
      separatedMoment H A t (merge q e p) S := by
  unfold separatedMoment
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [forall_mem_insert,merge_iff hp hx]
  split_ifs <;> first | rfl | simp only [sub_self,sub_zero] | tauto
  all_goals tauto

theorem separatedLaw_proof : separatedLaw := by
  intro m r H hh t ht hr A ha q hq S
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (H+1)
  induction S using Finset.induction_on generalizing q with
  | empty => simpa using complete_bound hh ht hr ha hq
  | @insert e S he ih =>
    have hm (z) : Squarefree (merge q e p z) := by
      unfold merge
      split
      · exact squarefree_lcm (hq z) hprime.squarefree
      exact hq z
    rw [separate_insert (show H < p from hp),card_insert_of_notMem he,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih q hq) (ih _ hm)).trans_eq (by ring))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.separatedLaw_proof
