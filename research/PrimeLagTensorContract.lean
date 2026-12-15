/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorEliminate

/-! # Counting-measure tensor contraction on an arbitrary graph -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

open TensorSpace

private theorem collapse {V E : Type} [Fintype V] [Fintype E] {B : V → Finset E}
    (hb : twoEnds B) (q : E → ℕ) (S : Finset E)
    (f : V → (E → ℕ) → ℝ) (hf : Local B f) (hp : ∀ v r, 0 ≤ f v r) :
    (∑ r ∈ space q S, ∏ v, f v r) ^ 2 ≤ ∏ v, ∑ r ∈ space q (S ∩ B v), f v r ^ 2 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp only [space_empty,empty_inter,sum_singleton,prod_pow,le_refl]
  | @insert e S he ih =>
    rw [TensorSpace.split _ he]
    refine (pow_le_pow_left₀ (sum_nonneg fun r _ ↦ sum_nonneg fun i _ ↦
      prod_nonneg fun v _ ↦ hp _ _) (sum_le_sum fun r _ ↦ step_bound hb hf hp e r) 2).trans ?_
    refine (ih _ (step_local hf e) (step_pos hp e)).trans_eq ?_
    exact prod_congr rfl fun v _ ↦ step_norm he _

private noncomputable def liftTensor {E : Type} (S : Finset E) (q : E → ℕ)
    (f : (∀ e : ↥S, Fin (q e.val)) → ℝ) (r : E → ℕ) : ℝ :=
  if h : ∀ e : ↥S, r e.val < q e.val then |f fun e ↦ ⟨r e.val,h e⟩| else 0

private theorem lift_eq {E : Type} {S : Finset E} {q : E → ℕ}
    (f : (∀ e : ↥S, Fin (q e.val)) → ℝ) (s : ∀ e : ↥S, Fin (q e.val)) (r : E → ℕ)
    (h : ∀ e : ↥S, r e.val = (s e).val) : liftTensor S q f r = |f s| := by
  have hs (e : ↥S) : r e.val < q e.val := (h e).trans_lt (s e).isLt
  rw [liftTensor,dif_pos hs]
  exact congrArg (fun x ↦ |f x|) (funext fun e ↦ Fin.ext (h e))

theorem contractionLaw_proof : contractionLaw := by
  intro V E _ _ B hb q f
  let F (v : V) := liftTensor (B v) q (f v)
  have h₁ : Local B F := by
    intro v r s h
    unfold F liftTensor
    split
    · rename_i hr
      rw [dif_pos (show ∀ e : ↥(B v), s e.val < q e.val from
        fun e ↦ (h _ e.property).symm.trans_lt (hr e))]
      exact congrArg (fun x ↦ |f v x|) (funext fun e ↦ Fin.ext (h _ e.property))
    rename_i hr
    have hn : ¬ ∀ e : ↥(B v), s e.val < q e.val :=
      fun hs ↦ hr fun e ↦ (h _ e.property).trans_lt (hs e)
    rw [dif_neg hn]
  have h₂ (v r) : 0 ≤ F v r := by unfold F liftTensor; split <;> positivity
  have h := collapse hb q univ F h₁ h₂
  simp only [univ_inter] at h
  have hr (v) : ∑ r ∈ space q (B v), F v r ^ 2 =
      ∑ s : ∀ e : ↥(B v), Fin (q e.val), f v s ^ 2 := by
    rw [packed]
    refine sum_congr rfl fun s _ ↦ ?_
    unfold F
    rw [lift_eq _ s _ fun e ↦ by simp [pack,e.property],sq_abs]
  simp_rw [hr] at h
  have hu : ∑ r ∈ space q univ, ∏ v, F v r =
      ∑ r : ∀ e : E, Fin (q e), |∏ v, f v (fun e ↦ r e.val)| := by
    symm
    refine sum_bij (fun s _ e ↦ (s e).val) ?_ ?_ ?_ ?_
    · exact fun s _ ↦ mem_space.mpr ⟨fun e _ ↦ (s e).isLt,fun e he ↦ (he (mem_univ _)).elim⟩
    · exact fun _ _ _ _ h ↦ funext fun e ↦ Fin.ext (congrFun h e)
    · intro r hr
      exact ⟨fun e ↦ ⟨r e,(mem_space.mp hr).1 e (mem_univ _)⟩,mem_univ _,rfl⟩
    intro s _
    rw [abs_prod]
    exact prod_congr rfl fun v _ ↦ (lift_eq _ _ _ fun _ ↦ rfl).symm
  rw [hu] at h
  refine le_trans ?_ h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs ..) _

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.contractionLaw_proof
