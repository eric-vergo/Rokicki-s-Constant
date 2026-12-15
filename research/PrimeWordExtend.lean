/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordPeriod
import research.PrimeWordSixTargets

/-! # Six triple prefixes force unique extensions along good runs -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem extension_card {I J : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hc : (I.image (primeBlock k)).card ≤ k+2) (h₃ : 6 ≤ (I.image (primeBlock 3)).card)
    (hJ : ∀ i ∈ J, ∀ t ≤ k, i+t ∈ I) :
    (J.image (primeBlock (k+2))).card ≤ k+2 := by
  obtain ⟨j,hj,hjk,he⟩ := deterministic_from (I := I) hk (by omega)
  have hstep (x : ℕ) (hx : x ∈ J) (y : ℕ) (hy : y ∈ J)
      (e : primeBlock k x = primeBlock k y) (t : ℕ) (ht : t ≤ k) :
      primeBlock (j+1) (x+t) = primeBlock (j+1) (y+t) := by
    apply he _ (hJ x hx t ht) _ (hJ y hy t ht)
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      exact funext fun s ↦ congrFun e (s.castLE hjk.le)
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      exact shift (he _ (hJ x hx t ht') _ (hJ y hy t ht') (ih ht'))
  let f (w : Fin (k+2) → Fin 2) : Fin k → Fin 2 := fun i ↦ w (i.castLE (by omega))
  refine le_trans (card_le_card_of_injOn f ?_ ?_) hc
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨i,hJ _ hi 0 (by omega),rfl⟩
  intro u hu v hv e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  change primeBlock k x = primeBlock k y at e
  funext i
  by_cases hi : i.val < k
  · exact congrFun e ⟨i,hi⟩
  have hh := congrFun (hstep x hx y hy e k le_rfl) ⟨i.val-k,by omega⟩
  apply Fin.ext
  simpa only [primeBlock,Nat.add_assoc,Nat.add_sub_of_le (not_lt.mp hi)] using
    congrArg Fin.val hh

end RokickiConstant.MarkedMoments.Lag.Words
