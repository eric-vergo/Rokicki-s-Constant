/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWordTargets
import research.GapRankMinimum
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # A finite rank-word bound at arbitrary stride -/

open Finset
namespace RokickiConstant.GapCarry

theorem image_count_by_code {α β : Type} [DecidableEq α] (I : Finset ℕ)
    (f : ℕ → α) (g : ℕ → β) {S : Finset β} (hs : ∀ i ∈ I, g i ∈ S)
    (he : ∀ i ∈ I, ∀ j ∈ I, g i = g j → f i = f j) : (I.image f).card ≤ S.card := by
  classical
  let a (u : α) := if hu : u ∈ I.image f then (mem_image.mp hu).choose else 0
  have ha (u) (hu : u ∈ I.image f) : a u ∈ I ∧ f (a u) = u := by
    simpa only [a,hu,dite_true] using (mem_image.mp hu).choose_spec
  refine card_le_card_of_injOn (fun u ↦ g (a u)) (fun u hu ↦ hs _ (ha u hu).1) ?_
  intro u hu v hv h
  exact (ha u hu).2.symm.trans ((he _ (ha u hu).1 _ (ha v hv).1 h).trans (ha v hv).2)

private def scoreWord (d h : ℕ) (f : ℕ → ℕ) (i : ℕ) (j : Fin (h+1)) := f (i+d*j.val)

private noncomputable def packedWord (A d h : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    Fin (h+2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (A-∑ j, scoreWord d h f i j) (scoreWord d h f i))

private theorem packed_mem {A d h i : ℕ} {f : ℕ → ℕ}
    (ha : ∑ j, scoreWord d h f i j ≤ A) :
    packedWord A d h f i ∈ (univ : Finset (Fin (h+2))).finsuppAntidiag A := by
  refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
  rw [Fin.sum_univ_succ]
  simpa [packedWord] using Nat.sub_add_cancel ha

private theorem packed_decode {N L t d h A i k : ℕ} {f : ℕ → ℕ}
    (hf : signatureCode N L t f) (hi : N ≤ i) (hi' : i+d*h < 2*N)
    (hk : N ≤ k) (hk' : k+d*h < 2*N) (hp : i ≡ k [MOD t])
    (he : packedWord A d h f i = packedWord A d h f k) :
    signatureWord L d h i = signatureWord L d h k := by
  funext j
  have hj := Nat.mul_le_mul_left d (Nat.le_of_lt_succ j.isLt)
  have hv := DFunLike.congr_fun he j.succ
  simp [packedWord,scoreWord] at hv
  exact hf _ (mem_Ico.mpr ⟨by omega,by omega⟩) _ (mem_Ico.mpr ⟨by omega,by omega⟩)
    (hp.add_right _) hv

theorem phase_word_bound {N L t : ℕ} (d h A : ℕ) (hN : d*h ≤ N)
    (ht : 0 < t) {f : ℕ → ℕ} (hf : signatureCode N L t f) :
    ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+d*h < 2*N) ∧
      (N-d*h-I.card)*(A+1) ≤ (h+1)*∑ i ∈ Ico N (2*N), f i ∧
      (I.image fun i ↦ (i%t,signatureWord L d h i)).card ≤ t * (A+h+1).choose (h+1) := by
  let D := Ico N (2*N-d*h)
  let w (i) := ∑ j, scoreWord d h f i j
  let I := D.filter fun i ↦ w i ≤ A
  have hh (i) (hi : i ∈ D) : N ≤ i ∧ i+d*h < 2*N := by
    have := mem_Ico.mp hi
    omega
  have hi (i) (hu : i ∈ I) := hh i (mem_filter.mp hu).1
  refine ⟨I,fun i h ↦ mem_Ico.mpr ⟨(hi i h).1,by have := (hi i h).2; omega⟩,
    fun _ h ↦ (hi _ h).2,?_,?_⟩
  · have hs : ∑ i ∈ D, w i ≤ (h+1)*∑ i ∈ Ico N (2*N), f i := by
      unfold w
      rw [sum_comm]
      have hb (j : Fin (h+1)) (_ : j ∈ univ) : ∑ i ∈ D, scoreWord d h f i j ≤ ∑ i ∈ Ico N (2*N), f i := by
        unfold scoreWord D
        rw [sum_Ico_add']
        refine sum_le_sum_of_subset ?_ (f := f)
        have := Nat.mul_le_mul_left d (Nat.le_of_lt_succ j.isLt)
        exact Ico_subset_Ico (by omega) (by omega)
      exact (sum_le_sum hb).trans_eq (by simp)
    have ht : (D \ I).card = N-d*h-I.card := by
      rw [card_sdiff_of_subset (filter_subset _ _)]
      unfold I D
      rw [Nat.card_Ico]
      omega
    rw [← ht,← smul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset (sdiff_subset (s := D) (t := I))
      (f := w)).trans hs)
    intro i hm
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hm
    exact Nat.lt_of_not_ge fun h ↦ hy (mem_filter.mpr ⟨hx,h⟩)
  · let S := (univ : Finset (Fin (h+2))).finsuppAntidiag A
    have hc : S.card = (A+h+1).choose (h+1) := by
      rw [show A+h+1=A+(h+1) by omega,← Nat.choose_symm_add]
      unfold S
      rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin]
      congr 1
      omega
    conv_rhs => rw [← hc,← card_range (n := t),← card_product]
    refine image_count_by_code I _ (fun i ↦ (i%t,packedWord A d h f i)) ?_ ?_
    · exact fun i hu ↦ mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),
        packed_mem (mem_filter.mp hu).2⟩
    · intro i hi' j hj h
      exact Prod.ext (Prod.mk.inj h).1 (packed_decode hf (hi _ hi').1 (hi _ hi').2 (hi _ hj).1 (hi _ hj).2
        (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem taggedWordLaw_proof : taggedWordLaw := by
  intro N d h A hN
  obtain ⟨f,hf,he⟩ := shortRankSum_attained N
  rw [← he]
  exact phase_word_bound d h A hN (rankPeriod_pos N) hf

theorem rankWordLaw_proof : rankWordLaw := by
  intro N d h A hN
  obtain ⟨I,hi,hh,hb,hs⟩ := taggedWordLaw_proof N d h A hN
  have he := card_image_le (s := I.image (taggedWord N d h)) (f := Prod.snd)
  rw [image_image] at he
  exact ⟨I,hi,hh,hb,he.trans hs⟩

end RokickiConstant.GapCarry
