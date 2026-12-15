/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorLocalSigns

/-! # Positive terms of order indivisible by four have bounded rank -/

open Finset
open scoped symmDiff
namespace RokickiConstant.PrimeXor.LocalSigns
open GapWords DampedRace

variable {L m n d i j : ℕ} {J : Finset ℕ} {S : Set ℕ}

private theorem shift_symm (A B : Finset ℕ) (k : ℕ) :
    shift (A ∆ B) k = shift A k ∆ shift B k :=
  image_symmDiff _ _ (add_right_injective k)

private theorem shift_comm (A : Finset ℕ) (k l : ℕ) :
    shift (shift A k) l = shift (shift A l) k := by
  simp only [DampedRace.shift,image_image]
  congr 1
  funext a
  simp only [Function.comp_apply]
  omega

private theorem swap_mask (J : Finset ℕ) (d i j : ℕ) :
    shift (J ∆ shift J d) i ∆ shift (J ∆ shift J d) j =
      (shift J i ∆ shift J j) ∆ shift (shift J i ∆ shift J j) d := by
  rw [shift_symm,shift_symm,shift_comm J d i,shift_comm J d j,
    symmDiff_symmDiff_symmDiff_comm,shift_symm]

private theorem bound_offset (hj : J ⊆ range L) (hi : i < L) :
    ∀ a ∈ shift J i, a < 2*L := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have := mem_range.mp (hj hb)
  omega

private theorem even_size (A B : Finset ℕ) (h : A.card = B.card) : Even (A ∆ B).card := by
  have he : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext
    simp [mem_symmDiff]
    tauto
  rw [he,card_sdiff_of_subset ((inter_subset_left.trans subset_union_left) : A ∩ B ⊆ A ∪ B)]
  have := card_union_add_card_inter A B
  exact ⟨A.card - (A ∩ B).card,by omega⟩

theorem local_mask (hj : J ⊆ range L) (hi : i < L) (hk : j < L)
    (h : ¬4 ∣ (shift (J ∆ shift J d) i ∆ shift (J ∆ shift J d) j).card) :
    d < 2*L ∧ ∀ a ∈ shift (J ∆ shift J d) i ∆ shift (J ∆ shift J d) j, a < d+2*L := by
  let T := shift J i ∆ shift J j
  have ht : ∀ a ∈ T, a < 2*L := by
    intro a ha
    exact (mem_union.mp (symmDiff_subset_union ha)).elim
      (bound_offset hj hi a) (bound_offset hj hk a)
  rw [swap_mask] at h ⊢
  constructor
  · by_contra! hd
    have hu : Disjoint T (shift T d) := by
      refine disjoint_left.mpr ?_
      intro a ha hb
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb
      have := ht _ ha
      omega
    apply h
    obtain ⟨u,he⟩ : Even T.card := even_size _ _
      (by simp only [DampedRace.shift,card_image_of_injective _ (add_right_injective _)])
    rw [symmDiff_eq_union hu,card_union_of_disjoint hu,
      show (shift T d).card = T.card from card_image_of_injective _ (add_right_injective _)]
    exact ⟨u,by omega⟩
  intro a ha
  rcases mem_union.mp (symmDiff_subset_union ha) with hb|hb
  · have := ht _ hb
    omega
  obtain ⟨b,hb₀,rfl⟩ := mem_image.mp hb
  have := ht _ hb₀
  omega

private theorem character_row (h : ¬4 ∣ J.card) (hm : m ≤ n)
    (hd : n-m < 2*L) (hb : ∀ a ∈ J, a < n-m+2*L) :
    Row L n (fun x ↦ character x J m - character (parityCode 4 x) J m) := by
  let T := shift J m
  have hn : ¬4 ∣ T.card := by
    rwa [show T.card = J.card from card_image_of_injective _ (add_right_injective _)]
  have ht : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun e ↦ hn (e ▸ dvd_zero 4)))
  have hu (a) (ha : a ∈ T) : a+3 ≤ n+4*L ∧ n+3 ≤ a+4*L := by
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ha
    have := hb _ hb'
    omega
  have he (x : Stream) : character (parityCode 4 x) J m = character x (residual 4 T) 0 := by
    simpa [T] using code_character (by decide : 0 < 4) x J 0 m
  have he' (x : Stream) : character x J m = character x T 0 := by
    simpa [T] using character_shift x J 0 m
  simp_rw [he,he']
  refine Row.sub (.atom T ht (fun a ha ↦ by have := hu a ha; omega))
    (.atom _ (residual_nonempty (by decide : 0 < 4) hn) ?_)
  intro a ha
  rcases mem_union.mp (symmDiff_subset_union ha) with ht|ht
  · have := hu a ht
    omega
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have := hu _ hb
  unfold rotate
  omega

open scoped Classical in
noncomputable def term (S : Set ℕ) (m i j : ℕ) (I : Finset ℕ) (x : Stream) : ℝ :=
  if (shift I i ∆ shift I j).card ∈ S then
    character x I (m+i)*character x I (m+j) else 0

theorem term_row (hs : ∀ q : ℕ, 0 < q → 4*q ∉ S) (hj : J ⊆ range L)
    (hi : i < L) (hk : j < L) (hm : m ≤ n) :
    let I := J ∆ shift J (n-m)
    let f := fun x ↦ term S m i j I x - term S m i j I (parityCode 4 x)
    Row L n f ∧ (2*L ≤ n-m → ∀ x, f x = 0) := by
  classical
  intro I f
  let T := shift I i ∆ shift I j
  have hz (he : f = fun _ ↦ 0) : Row L n f ∧ (2*L ≤ n-m → ∀ x, f x = 0) := by
    rw [he]
    exact ⟨Row.zero,fun _ _ ↦ rfl⟩
  by_cases hu : T.card ∈ S
  · have he : f = fun x ↦ character x T m - character (parityCode 4 x) T m := by
      funext x
      unfold f term
      rw [ite_eq_left hu,ite_eq_left hu]
      simp only [T,character_shift,character_mul]
    by_cases ht : T = ∅
    · apply hz
      simp [he,ht,character]
    have hd : ¬4 ∣ T.card := by
      rintro ⟨q,hq⟩
      have ht' := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
      exact hs q (by omega) (hq ▸ hu)
    obtain ⟨hd',hb⟩ := local_mask hj hi hk (d := n-m) hd
    rw [he]
    exact ⟨character_row hd hm hd' hb,fun h ↦ (hd'.not_ge h).elim⟩
  apply hz
  funext x
  unfold f term
  rw [ite_eq_right hu,ite_eq_right hu,sub_self]

end RokickiConstant.PrimeXor.LocalSigns

#print axioms RokickiConstant.PrimeXor.LocalSigns.term_row
