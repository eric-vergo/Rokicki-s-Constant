/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketCode
import research.GapCoverTargets

/-! # Triangular recovery from a mix of prime offsets and packet numerators -/

open Finset
namespace RokickiConstant.GapCarry

private noncomputable def mixedCode {h : ℕ} (J : Finset (Fin h)) (n : ℕ) :
    (J → ℕ) × (↥(Jᶜ) → ℕ) :=
  (fun j ↦ blockNumerator n (j.val.val+1), fun j ↦ primeOffset n (j.val.val+1))

private theorem mixedCode_recovers {h n m : ℕ} {J : Finset (Fin h)}
    (he : mixedCode J n = mixedCode J m) : packetTuple h n = packetTuple h m := by
  have hu (t : ℕ) (ht : t ≤ h) : primeOffset n t = primeOffset m t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp [primeOffset]
      | succ t =>
        let j : Fin h := ⟨t,ht⟩
        by_cases hj : j ∈ J
        · have hp : blockNumerator n (t+1) = blockNumerator m (t+1) :=
            congrFun (congrArg Prod.fst he) ⟨j,hj⟩
          have hs (i : ℕ) (hi : i ≤ t) := ih i (by omega) (by omega)
          rw [offset_rec,offset_rec,offset_congr hs,hs t le_rfl] at hp
          have := hs t le_rfl
          have := offset_mono n (show t < t+1 by omega)
          have := offset_mono m (show t < t+1 by omega)
          change primeOffset n (t+1) = primeOffset m (t+1)
          omega
        · exact congrFun (congrArg Prod.snd he) ⟨j,mem_compl.mpr hj⟩
  exact image_congr fun j hj ↦ hu _ (Nat.le_of_lt_succ (mem_range.mp hj))

theorem mixed_tuple_count {h H : ℕ} (J : Finset (Fin h)) (I : Finset ℕ)
    (hb : ∀ i ∈ I, primeOffset i h ≤ H) {B : ℝ}
    (hs : ∀ j ∈ J, ((I.image fun i ↦ blockNumerator i (j.val+1)).card:ℝ) ≤ B) :
    ((I.image (packetTuple h)).card:ℝ) ≤ B^J.card * ((H:ℝ)+1)^(h-J.card) := by
  classical
  let T := I.image (packetTuple h)
  let f (u : Finset ℕ) := if hu : u ∈ T then (mem_image.mp hu).choose else 0
  have hf (u) (hu : u ∈ T) : f u ∈ I ∧ packetTuple h (f u) = u := by
    simpa only [f,hu,dite_true] using (mem_image.mp hu).choose_spec
  let A := Fintype.piFinset fun j : J ↦ I.image fun i ↦ blockNumerator i (j.val.val+1)
  let D := Fintype.piFinset fun _ : ↥(Jᶜ) ↦ range (H+1)
  have ht : T.card ≤ (A ×ˢ D).card := by
    refine card_le_card_of_injOn (fun u ↦ mixedCode J (f u)) ?_ ?_
    · intro u hu
      have hi := (hf u hu).1
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_image_of_mem _ hi,
        Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (((offset_mono (f u)).monotone j.val.isLt).trans (hb _ hi))
    · intro u hu v hv he
      exact (hf u hu).2.symm.trans ((mixedCode_recovers he).trans (hf v hv).2)
  have ha : (A.card:ℝ) ≤ B^J.card := by
    unfold A
    rw [Fintype.card_piFinset,Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hs j.val j.property)).trans_eq
      (by simp)
  have hd : (D.card:ℝ) = ((H:ℝ)+1)^(h-J.card) := by simp [D, card_compl]
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [card_product,Nat.cast_mul,hd]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

end RokickiConstant.GapCarry
