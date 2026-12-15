/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorContract
import research.PrimeLagTensorVertex

/-! # Signed offset sums with overlapping congruence conditions -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {V E : Type} [Fintype V] [Fintype E] {B : V → Finset E} {q : E → ℕ}

private theorem edge_sum (hb : twoEnds B) (hq : ∀ e, Squarefree (q e))
    (A : V → ℕ → Prop) (x : V → ℕ) (f : V → ℝ) :
    (∑ r : ∀ e, Fin (q e), ∏ v, if A v (x v) ∧
        ∀ e : ↥(B v), x v ≡ (r e.val).val [MOD q e.val] then f v else 0) =
      if (∀ v, A v (x v)) ∧ (∀ v w, ∀ e ∈ B v, e ∈ B w → x v ≡ x w [MOD q e])
      then ∏ v, f v else 0 := by
  have he (e : E) : ∃ v, e ∈ B v := by
    obtain ⟨a,_,_,h⟩ := hb e
    exact ⟨a,(h a).mpr (.inl rfl)⟩
  choose u hu using he
  let R (e : E) : Fin (q e) := ⟨x (u e) % q e,Nat.mod_lt _ (hq e).ne_zero.bot_lt⟩
  let Good (r : ∀ e, Fin (q e)) :=
    ∀ v, A v (x v) ∧ ∀ e : ↥(B v), x v ≡ (r e.val).val [MOD q e.val]
  have ha (r : ∀ e, Fin (q e)) :
      (∏ v, if A v (x v) ∧ ∀ e : ↥(B v), x v ≡ (r e.val).val [MOD q e.val]
        then f v else 0) = if Good r then ∏ v, f v else 0 := by
    rw [prod_ite_zero]
    simp only [Good,mem_univ,true_implies]
  simp_rw [ha]
  rw [sum_eq_single_of_mem R (mem_univ _)]
  · refine if_congr ⟨fun h ↦ ⟨fun v ↦ (h v).1,fun v w e hv hw ↦
      ((h v).2 ⟨e,hv⟩).trans ((h w).2 ⟨e,hw⟩).symm⟩,fun h v ↦ ⟨h.1 v,fun e ↦ ?_⟩⟩ rfl rfl
    exact (h.2 _ _ _ e.property (hu e.val)).trans
      (Nat.ModEq.symm (show (R e.val).val ≡ x (u e.val) [MOD q e.val] from Nat.mod_mod ..))
  intro r _ hn
  exact if_neg fun h ↦ hn (funext fun e ↦
    (residue_unique (hq e).ne_zero.bot_lt _ _).mp ((h (u e)).2 ⟨e,hu e⟩))

theorem graphMomentLaw_proof : graphMomentLaw := by
  intro V E _ _ B hb q hq H t ht A ha
  have h := contractionLaw_proof V E B hb q (fun v ↦ vertexSum (B v) q H (t v) (A v))
  refine le_trans ?_ (h.trans (prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun v _ ↦ vertexLaw_proof E (B v) q (fun e _ ↦ hq e) H (t v) (ht v) _ (ha v))))
  unfold vertexSum
  simp_rw [prod_univ_sum]
  rw [sum_comm (s := (univ : Finset (∀ e : E, Fin (q e))))]
  refine le_of_eq (congrArg (· ^ 2) (sum_congr rfl fun x _ ↦ ?_))
  exact (edge_sum hb hq A x (fun v ↦ turnRe (x v) ^ (t v))).symm

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.graphMomentLaw_proof
