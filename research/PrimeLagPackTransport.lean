/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackGrid
import research.PrimeLagFinite

/-! # Transporting antipodal shifts through a zero-padded shell -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

variable {S : Finset ℕ} {k m n d : ℕ} {x : ℤ}

/-- Each exceptional index is charged only once. -/
def transport (f : ℤ → ℝ) (x : ℤ) (k m : ℕ) : Prop :=
  ∃ s : Finset ℤ, s.card ≤ m ∧ ∀ i ∉ s, f (i+x) = (-1)^k * f i

private theorem transport.neg {f : ℤ → ℝ} (h : transport f x 1 m) :
    transport f (-x) 1 m := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨s.image (· + x),card_image_le.trans hs,fun i hi ↦ ?_⟩
  have ht := h (i + -x) fun he ↦ hi (mem_image.mpr ⟨_,he,by omega⟩)
  rw [show i + -x + x = i by omega,pow_one] at ht
  rw [pow_one]
  linarith only [ht]

private theorem transport.step {f : ℤ → ℝ} {y : ℤ}
    (h : transport f x k (k*m)) (g : transport f y 1 m) :
    transport f (x+y) (k+1) ((k+1)*m) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,g⟩ := g
  refine ⟨s ∪ t.image (· - x),?_,?_⟩
  · rw [Nat.add_mul,one_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hs (card_image_le.trans ht))
  intro i hi
  have h₁ : i ∉ s := fun hu ↦ hi (mem_union_left _ hu)
  have h₂ : i+x ∉ t := fun hu ↦ hi (mem_union_right _ (mem_image.mpr ⟨_,hu,by omega⟩))
  rw [← add_assoc,g (i+x) h₂,h i h₁,pow_one,pow_succ]
  ring

theorem Walk.transport {f : ℤ → ℝ} (hw : Walk S k x)
    (h : ∀ a ∈ S, transport f a 1 m) : transport f x k (k*m) := by
  induction hw with
  | zero => exact ⟨∅,by simp,by simp⟩
  | add _ ha ih => exact ih.step (h _ ha)
  | sub _ ha ih =>
    rw [sub_eq_add_neg]
    exact ih.step (h _ ha).neg

noncomputable def frame (n : ℕ) (i : ℤ) : ℝ :=
  if (n:ℤ) ≤ i ∧ i < 2*n then raceSign i.toNat else 0

theorem step_frame (h : lagMatches n d + 2*d ≤ m) : transport (frame n) d 1 m := by
  let A := (Ico n (2*n-d)).filter fun i ↦ rokickiDigit i = rokickiDigit (i+d)
  let B := Ico ((n:ℤ)-d) n
  let C := Ico (2*(n:ℤ)-d) (2*n)
  have hb : B.card = d := by simp [B,Int.card_Ico]
  have hc : C.card = d := by simp [C,Int.card_Ico]
  refine ⟨(A.image (fun i : ℕ ↦ (i:ℤ))) ∪ (B ∪ C),?_,?_⟩
  · refine (card_union_le ..).trans ((Nat.add_le_add card_image_le (card_union_le ..)).trans ?_)
    rw [hb,hc,← two_mul]
    exact h
  intro i hi
  have h₁ : i ∉ B := fun hm ↦ hi (mem_union_right _ (mem_union_left _ hm))
  have h₂ : i ∉ C := fun hm ↦ hi (mem_union_right _ (mem_union_right _ hm))
  simp only [B,C,mem_Ico] at h₁ h₂
  rw [pow_one,neg_one_mul,frame,frame]
  by_cases hs : (n:ℤ) ≤ i ∧ i < 2*n
  · rw [if_pos hs,if_pos (by omega)]
    have hn : rokickiDigit i.toNat ≠ rokickiDigit (i.toNat+d) := by
      intro he
      exact hi (mem_union_left _ (mem_image.mpr
        ⟨i.toNat,mem_filter.mpr ⟨mem_Ico.mpr (by omega),he⟩,by omega⟩))
    have he := sign_pair i.toNat (i.toNat+d)
    rw [if_neg hn,mul_zero,abs_eq_zero] at he
    rw [show (i+(d:ℤ)).toNat = i.toNat+d by omega]
    linarith only [he]
  rw [if_neg hs,if_neg (by omega),neg_zero]

theorem odd_frame (h : transport (frame n) d (2*k+1) m) : lagMatches n d ≤ m := by
  obtain ⟨s,hs,h⟩ := h
  unfold lagMatches
  refine le_trans (card_le_card_of_injOn (fun i : ℕ ↦ (i:ℤ)) ?_ ?_) hs
  · intro i hi
    obtain ⟨hu,he⟩ := mem_filter.mp hi
    have := mem_Ico.mp hu
    by_contra hn
    have ht := h i hn
    rw [frame,if_pos (by omega),frame,if_pos (by omega),Int.toNat_natCast,
      show ((i:ℤ)+d).toNat = i+d by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,
      neg_one_mul] at ht
    have ha := sign_pair i (i+d)
    rw [if_pos he,ht,add_neg_cancel,abs_zero] at ha
    norm_num at ha
  intro i _ j _ he
  change (i:ℤ) = j at he
  exact_mod_cast he

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.Walk.transport
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.step_frame
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.odd_frame
