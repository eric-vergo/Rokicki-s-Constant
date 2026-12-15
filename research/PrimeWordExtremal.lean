/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalPeak
import research.PrimeWordLoopBinary

/-! # Exact minimum number of words on two opposite binary returns -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {x y u v k K : ℕ}

theorem opposite.shorten (h : opposite z K x y u v) (hk : k ≤ K) :
    opposite z k x y u v := by
  have pr {a b : ℕ} (e : word z K a = word z K b) :
      word z k a = word z k b := funext fun i ↦ congrFun e (i.castLE hk)
  obtain ⟨ha,hb,e,f,g,hp,hq⟩ := h
  exact ⟨ha,hb,pr e,pr f,pr g,hp,hq⟩

lemma opposite.grow (h : opposite z k x y u v) :
    visits z k x y u v < visits z (k+1) x y u v := by
  let I := Icc x y ∪ Icc u v
  obtain ⟨ha,hb,e,f,g,hp,hq⟩ := h
  obtain ⟨A,ea,ta⟩ := of_interval (I := I) ha e subset_union_left
  obtain ⟨C,ec,tc⟩ := of_interval (I := I) hb g subset_union_right
  exact (sharp_growth (A := A) (C := C) (by rw [ea,ec,f])
    (by rwa [ta]) (by rwa [tc])).1

theorem opposite.truncate (h : opposite z K x y u v) (hk : k ≤ K) :
    visits z k x y u v + K ≤ visits z K x y u v + k := by
  induction K, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj := h.shorten (Nat.le_succ j)
    have := ih hj
    have := hj.grow
    omega

theorem binaryWitnessLaw_proof : binaryWitnessLaw := by
  intro t ht
  obtain ⟨z,p,v,K,_,hu,hp,hv,h,hc⟩ := Extremal.peak t ht
  refine ⟨z,p,v,hp,hv,fun k _ hk ↦ ?_⟩
  have hle : k ≤ K := by omega
  exact ⟨h.shorten hle,by have := h.truncate hle; omega⟩

theorem excess_le (k t : ℕ) :
    ⌈Real.sqrt (2*k-1:ℝ)⌉₊ ≤ t ↔ 2*k ≤ t^2+1 := by
  rw [Nat.ceil_le,Real.sqrt_le_iff,and_iff_right (Nat.cast_nonneg _),sub_le_iff_le_add]
  norm_cast

theorem opposite.minimum (h : opposite z k x y u v) (hk : 0 < k) :
    k+⌈Real.sqrt (2*k-1:ℝ)⌉₊ ≤ visits z k x y u v := by
  let S := (Icc x y ∪ Icc u v).image (word z k)
  obtain ⟨ha,hb,e,f,g,hp,hq⟩ := h
  have ht := sharpBinaryLoopLaw_proof z k (S.card-k) hk S (by omega)
    x y u v ha hb e f g (fun i hi ↦ mem_image_of_mem _ (mem_union_left _ hi))
    (fun i hi ↦ mem_image_of_mem _ (mem_union_right _ hi)) hp hq
  have hd : k ≤ S.card := by
    by_contra! hl
    rw [Nat.sub_eq_zero_of_le hl.le] at ht
    norm_num at ht
    omega
  change k+_ ≤ S.card
  have := (excess_le ..).mpr ht
  omega

theorem binaryMinimumLaw_proof : binaryMinimumLaw := by
  intro k hk
  let t := ⌈Real.sqrt (2*k-1:ℝ)⌉₊
  have ht : 2*k ≤ t^2+1 := (excess_le ..).mp le_rfl
  have hp : 0 < t := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at ht
    norm_num at ht
    omega
  obtain ⟨z,p,v,_,_,hs⟩ := binaryWitnessLaw_proof t hp
  obtain ⟨h,hc⟩ := hs k hk ht
  refine ⟨⟨z,0,p,p,v,h,le_antisymm hc (h.minimum hk)⟩,?_⟩
  rintro _ ⟨w,x,y,u,v,hw,rfl⟩
  exact hw.minimum hk

end RokickiConstant.MarkedMoments.Lag.Words.Loops

open RokickiConstant.MarkedMoments.Lag.Words.Loops
#print axioms Extremal.peak
#print axioms opposite.truncate
#print axioms binaryWitnessLaw_proof
#print axioms excess_le
#print axioms opposite.minimum
#print axioms binaryMinimumLaw_proof
