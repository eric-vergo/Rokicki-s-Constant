/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapThinTargets

/-! # Recovering the final offset from the preceding offsets and packet integer -/

open Finset
namespace RokickiConstant.GapCarry

noncomputable def primeOffset (n j : ℕ) := allPrime (n+j) - allPrime n

noncomputable def packetTuple (h n : ℕ) := (range (h+1)).image (primeOffset n)

theorem offset_add (n j : ℕ) : allPrime n + primeOffset n j = allPrime (n+j) := by
  exact Nat.add_sub_of_le ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.le_add_right n j))

theorem offset_mono (n : ℕ) : StrictMono (primeOffset n) := by
  intro i j h
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have := hm (show n+i < n+j by omega)
  have := offset_add n i
  have := offset_add n j
  omega

theorem packetTuple_card (h n : ℕ) : (packetTuple h n).card = h+1 := by
  rw [packetTuple, card_image_of_injective _ (offset_mono n).injective, card_range]

theorem packetTuple_prime (n h : ℕ) (a : ℕ) (ha : a ∈ packetTuple h n) :
    (allPrime n+a).Prime := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  rw [offset_add]
  exact Nat.prime_nth_prime _

private theorem offset_rec (n t : ℕ) :
    blockNumerator n (t+1) = 2*blockNumerator n t + (primeOffset n (t+1) - primeOffset n t) := by
  rw [blockNumerator]
  change 2 * blockNumerator n t + (allPrime (n+t+1)-allPrime (n+t)) = _
  have := offset_add n t
  have hs := offset_add n (t+1)
  rw [← Nat.add_assoc] at hs
  omega

private theorem offset_congr {n m t : ℕ}
    (he : ∀ j ≤ t, primeOffset n j = primeOffset m j) :
    blockNumerator n t = blockNumerator m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [offset_rec, offset_rec, ih (fun j hj ↦ he j (by omega)), he t (by omega),
      he (t+1) le_rfl]

private noncomputable def packetCode (t n : ℕ) : (Fin t → ℕ) × ℕ :=
  (fun j ↦ primeOffset n (j.val+1), blockNumerator n (t+1))

private theorem packetCode_recovers {t n m : ℕ} (he : packetCode t n = packetCode t m) :
    packetTuple (t+1) n = packetTuple (t+1) m := by
  have hu (j : ℕ) (hj : j ≤ t) : primeOffset n j = primeOffset m j := by
    cases j with
    | zero => simp [primeOffset]
    | succ j => exact congrFun (congrArg Prod.fst he) ⟨j, by omega⟩
  have hv : blockNumerator n (t+1) = blockNumerator m (t+1) := congrArg Prod.snd he
  rw [offset_rec, offset_rec, offset_congr hu, hu _ le_rfl] at hv
  have h₁ := offset_mono n (show t < t+1 by omega)
  have h₂ := offset_mono m (show t < t+1 by omega)
  have := hu t le_rfl
  unfold packetTuple
  refine image_congr fun j hj ↦ ?_
  have := mem_range.mp hj
  rcases le_or_gt j t with h|h
  · exact hu j h
  rw [show j = t+1 by omega]
  omega

/-- The dimension drops by one even for a set selected after seeing the packets. -/
theorem packetTuple_count (t H : ℕ) (S I : Finset ℕ)
    (hb : ∀ i ∈ I, primeOffset i (t+1) ≤ H)
    (hs : ∀ i ∈ I, blockNumerator i (t+1) ∈ S) :
    (I.image (packetTuple (t+1))).card ≤ (H+1)^t * S.card := by
  classical
  let T := I.image (packetTuple (t+1))
  let f (u : Finset ℕ) := if h : u ∈ T then (mem_image.mp h).choose else 0
  have hf (u) (hu : u ∈ T) : f u ∈ I ∧ packetTuple (t+1) (f u) = u := by
    simpa only [f, hu, dite_true] using (mem_image.mp hu).choose_spec
  let B := (Fintype.piFinset fun _ : Fin t ↦ range (H+1)) ×ˢ S
  have hB : B.card = (H+1)^t * S.card := by simp [B]
  rw [← hB]
  refine card_le_card_of_injOn (fun u ↦ packetCode t (f u)) ?_ ?_
  · intro u hu
    have hi := (hf u hu).1
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr ?_, hs _ hi⟩
    exact Nat.lt_succ_of_le (((offset_mono (f u)).monotone
      (show j.val+1 ≤ t+1 by omega)).trans (hb _ hi))
  · intro u hu v hv he
    exact (hf u hu).2.symm.trans ((packetCode_recovers he).trans (hf v hv).2)

end RokickiConstant.GapCarry
