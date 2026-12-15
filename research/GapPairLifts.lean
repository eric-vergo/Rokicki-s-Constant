/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLossTargets
import research.GapCoverCount

/-! # A word of k observed pairs leaves k free prime offsets -/

open Finset Real
namespace RokickiConstant.GapCarry

private theorem even_prefix {i j k : ℕ} (he : pairWord k i = pairWord k j)
    (u : ℕ) (hu : u ≤ k) :
    blockNumerator i (2*u) = blockNumerator j (2*u) := by
  have h (n t : ℕ) : blockNumerator n (2*(t+1)) =
      4*blockNumerator n (2*t) + blockNumerator (n+2*t) 2 := by
    rw [Nat.mul_succ]
    simp only [blockNumerator,Nat.add_zero,← Nat.add_assoc]
    omega
  induction u with
  | zero => rfl
  | succ u ih =>
    have hp : blockNumerator (i+2*u) 2 = blockNumerator (j+2*u) 2 := congrFun he ⟨u,hu⟩
    rw [h,h,ih (by omega),hp]

theorem pair_lifts {k H : ℕ} {I : Finset ℕ} (S : Finset (Fin k → ℕ))
    (hb : ∀ i ∈ I, primeOffset i (2*k) ≤ H) (hs : ∀ i ∈ I, pairWord k i ∈ S) :
    ((I.image (packetTuple (2*k))).card:ℝ) ≤ S.card * ((H:ℝ)+1)^k := by
  classical
  let f (u : Fin k) : Fin (2*k) := ⟨2*u.val+1, by omega⟩
  let J := univ.image f
  have hj : J.card = k := by
    have hf : Function.Injective f := by
      intro i j he
      have : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val he
      ext
      omega
    unfold J
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  refine image_cover_bound I S _ (fun i t ↦ pairWord k i = t)
    (fun i hi ↦ ⟨_,hs i hi,rfl⟩) _ ?_
  intro t _
  let _ : DecidablePred (fun i ↦ pairWord k i = t) := fun _ ↦ Classical.propDecidable _
  let T := I.filter fun i ↦ pairWord k i = t
  have hv (j) (hj : j ∈ J) :
      ((T.image fun i ↦ blockNumerator i (j.val+1)).card:ℝ) ≤ 1 := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro a ha b hbb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hbb
    change blockNumerator i (2*u.val+1+1) = blockNumerator l (2*u.val+1+1)
    rw [show 2*u.val+1+1=2*(u.val+1) by omega]
    exact even_prefix ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm) _ u.isLt
  refine (mixed_tuple_count J T (fun i hi ↦ hb _ (mem_filter.mp hi).1) hv).trans_eq ?_
  rw [hj,one_pow,one_mul,show 2*k-k=k by omega]

end RokickiConstant.GapCarry
