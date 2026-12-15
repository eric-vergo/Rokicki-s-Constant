/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordShellTargets

/-! # A short deterministic suffix of a low-complexity interval -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem deterministic_from {I : Finset ℕ} {u k : ℕ} (hu : u ≤ k)
    (h : (I.image (primeBlock k)).card + u < (I.image (primeBlock u)).card + k) :
    ∃ j, u ≤ j ∧ j < k ∧ ∀ x ∈ I, ∀ y ∈ I, primeBlock j x = primeBlock j y →
      primeBlock (j+1) x = primeBlock (j+1) y := by
  have hg : ∃ j, u ≤ j ∧ j < k ∧
      (I.image (primeBlock (j+1))).card ≤ (I.image (primeBlock j)).card := by
    by_contra! hn
    have hh (j : ℕ) (hj : u ≤ j) (hj' : j ≤ k) :
        (I.image (primeBlock u)).card + j ≤ (I.image (primeBlock j)).card + u := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have := ih (by omega)
        have := hn j hj hj'
        omega
    exact h.not_ge (hh k hu le_rfl)
  obtain ⟨j,hju,hj,hd⟩ := hg
  let f (w : Fin (j+1) → Fin 2) : Fin j → Fin 2 := fun i ↦ w i.castSucc
  have he : (I.image (primeBlock (j+1))).image f = I.image (primeBlock j) := by
    rw [image_image]; rfl
  have hi : Set.InjOn f (I.image (primeBlock (j+1))) :=
    card_image_iff.mp (le_antisymm card_image_le (by rw [he]; exact hd))
  exact ⟨j,hju,hj,fun u hu v hv e ↦ hi (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) e⟩

theorem shift {j u v : ℕ} (h : primeBlock (j+1) u = primeBlock (j+1) v) :
    primeBlock j (u+1) = primeBlock j (v+1) := by
  funext t
  apply Fin.ext
  simpa only [primeBlock,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using
    congrArg Fin.val (congrFun h t.succ)

theorem periodic_suffix {a b k : ℕ} (hab : a+k < b)
    (h : ((Ico a b).image (primeBlock k)).card ≤ k) :
    ∃ p : ℕ, 0 < p ∧ p ≤ k ∧ ∀ i, a+k ≤ i → i+p < b →
      raceSign (i+p) = raceSign i := by
  have h₀ : 0 < ((Ico a b).image (primeBlock 0)).card :=
    card_pos.mpr ((nonempty_Ico.mpr (by omega)).image _)
  obtain ⟨j,_,hj,he⟩ := deterministic_from (I := Ico a b) (Nat.zero_le k) (by omega)
  have hs : Set.MapsTo (primeBlock k) (Icc a (a+k)) ((Ico a b).image (primeBlock k)) :=
    fun i hi ↦ mem_image_of_mem _ (mem_Ico.mpr (by have := mem_Icc.mp hi; omega))
  obtain ⟨u,hu,v,hv,huv,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Nat.card_Icc]; omega) hs
  have ho : ∃ x ∈ Icc a (a+k), ∃ y ∈ Icc a (a+k), x < y ∧ primeBlock k x = primeBlock k y :=
    if hlt : u < v then ⟨u,hu,v,hv,hlt,heq⟩ else ⟨v,hv,u,hu,by omega,heq.symm⟩
  obtain ⟨x,hx,y,hy,hxy,e⟩ := ho
  rw [mem_Icc] at hx hy
  let p := y-x
  have hp : x+p = y := by unfold p; omega
  have eq (i : ℕ) (hi : x ≤ i) (hb : i+p < b) :
      primeBlock (j+1) i = primeBlock (j+1) (i+p) := by
    apply he i (mem_Ico.mpr (by omega)) (i+p) (mem_Ico.mpr (by omega))
    induction i, hi using Nat.le_induction with
    | base =>
      rw [hp]
      exact funext fun t ↦ congrFun e (t.castLE hj.le)
    | succ i hi ih =>
      rw [Nat.succ_add]
      exact shift (he i (mem_Ico.mpr (by omega)) (i+p) (mem_Ico.mpr (by omega)) (ih (by omega)))
  refine ⟨p,by omega,by omega,fun i hi hb ↦ ?_⟩
  have hd : rokickiDigit i = rokickiDigit (i+p) := by
    simpa [primeBlock] using congrArg Fin.val (congrFun (eq i (by omega) hb) 0)
  have hf (m : ℕ) : raceSign m = 1 - 2*(rokickiDigit m : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  rw [hf,hf,hd]

end RokickiConstant.MarkedMoments.Lag.Words
