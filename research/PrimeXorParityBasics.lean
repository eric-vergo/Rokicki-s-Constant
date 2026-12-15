/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorParityTargets

/-! # Parity blocks and cyclically invariant supports -/

open Finset
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

theorem character_mul (x : ℕ → Bit) (A B : Finset ℕ) (m : ℕ) :
    character x A m * character x B m = character x (A ∆ B) m := by
  have hsub : A ∩ B ⊆ A ∪ B := (inter_subset_left).trans subset_union_left
  have hsq : character x (A ∩ B) m ^ 2 = 1 := by rw [← sq_abs,abs_character,one_pow]
  have hd : A ∆ B = (A ∪ B) \ (A ∩ B) := by ext; simp [mem_symmDiff]; tauto
  unfold character at *
  rw [hd,← prod_union_inter,← prod_sdiff hsub,mul_assoc,← sq,hsq,mul_one]

theorem character_shift (x : ℕ → Bit) (I : Finset ℕ) (m a : ℕ) :
    character x I (m+a) = character x (shift I a) m := by
  rw [character,character,DampedRace.shift,prod_image (Set.injOn_of_injective
    (add_right_injective a))]
  simp only [add_assoc]

variable {s : ℕ}

theorem rotate_start (hs : 0 < s) (b n : ℕ) : rotate s (s*b+n) = s*b + rotate s n := by
  rw [rotate,rotate,Nat.add_comm (s*b) n,Nat.add_mul_div_left _ _ hs,Nat.add_mul_mod_self_left]
  ring

theorem rotate_slot (hs : 0 < s) (b : ℕ) {r : ℕ} (hr : r < s) :
    rotate s (s*b+r) = s*b + (r+1)%s := by
  rw [rotate_start hs,rotate,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,zero_mul,zero_add]

theorem rotate_injective (hs : 0 < s) : Function.Injective (rotate s) := by
  intro m n h
  have he (a) : rotate s a / s = a / s := by
    rw [rotate,Nat.add_comm,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt
      (Nat.mod_lt _ hs),Nat.zero_add]
  have hb := (he m).symm.trans ((congrArg (· / s) h).trans (he n))
  have hr (a) : (a%s+1)%s = if a%s+1=s then 0 else a%s+1 := by
    have := Nat.mod_lt a hs
    split
    · rename_i he
      rw [he,Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [rotate,rotate,hb,hr,hr] at h
  have ht : m%s = n%s := by split_ifs at h <;> omega
  exact (Nat.div_add_mod' m s).symm.trans (by rw [hb,ht,Nat.div_add_mod'])

private theorem block_closure (hs : 0 < s) {I : Finset ℕ} (hc : I.image (rotate s) = I)
    (b : ℕ) (hb : b ∈ I.image (· / s)) (r : ℕ) (hr : r < s) : s*b+r ∈ I := by
  have hn (a) (ha : a < s) (h : s*b+a ∈ I) : s*b+(a+1)%s ∈ I := by
    rw [← rotate_slot hs b ha,← hc]
    exact mem_image_of_mem _ h
  have hu (a : ℕ) (h : s*b+a ∈ I) (c : ℕ) (hac : a ≤ c) (hc' : c < s) :
      s*b+c ∈ I := by
    induction c,hac using Nat.le_induction with
    | base => exact h
    | succ c _ ih =>
      simpa only [Nat.mod_eq_of_lt hc'] using hn c (by omega) (ih (by omega))
  have hz : s*b+0 ∈ I := by
    obtain ⟨n,hin,rfl⟩ := mem_image.mp hb
    have hh : s*(n/s)+n%s ∈ I := by rw [Nat.div_add_mod]; exact hin
    have hw := Nat.mod_lt n hs
    have ht := hn (s-1) (by omega) (hu _ hh _ (by omega) (by omega))
    rwa [Nat.sub_add_cancel hs,Nat.mod_self] at ht
  exact hu 0 hz _ (Nat.zero_le _) hr

theorem invariant_dvd (hs : 0 < s) {I : Finset ℕ} (hc : I.image (rotate s) = I) :
    s ∣ I.card := by
  let B := I.image (· / s)
  let f (z : ℕ × ℕ) := s*z.1 + z.2
  have he : (B ×ˢ range s).image f = I := by
    ext n
    constructor
    · intro h
      obtain ⟨⟨b,r⟩,hh,rfl⟩ := mem_image.mp h
      rw [mem_product] at hh
      exact block_closure hs hc b hh.1 r (mem_range.mp hh.2)
    · intro h
      exact mem_image.mpr ⟨(n/s,n%s),mem_product.mpr ⟨mem_image_of_mem _ h,
        mem_range.mpr (Nat.mod_lt _ hs)⟩,Nat.div_add_mod n s⟩
  have hi : Set.InjOn f ↑(B ×ˢ range s) := by
    rintro ⟨b,r⟩ h ⟨c,t⟩ h' he'
    have hr : r < s := mem_range.mp (mem_product.mp h).2
    have ht : t < s := mem_range.mp (mem_product.mp h').2
    have hr' := congrArg (· % s) he'
    have hb' := congrArg (· / s) he'
    change (s*b+r)%s = (s*c+t)%s at hr'
    rw [Nat.add_comm (s*b),Nat.add_comm (s*c),Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt ht] at hr'
    change (s*b+r)/s = (s*c+t)/s at hb'
    rw [Nat.add_comm (s*b),Nat.add_comm (s*c),Nat.add_mul_div_left _ _ hs,
      Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt ht] at hb'
    exact Prod.ext (by simpa using hb') hr'
  rw [← he,card_image_of_injOn hi,card_product,card_range]
  exact dvd_mul_left _ _

def residual (s : ℕ) (I : Finset ℕ) := I ∆ I.image (rotate s)

theorem residual_nonempty (hs : 0 < s) {I : Finset ℕ} (hi : ¬ s ∣ I.card) :
    (residual s I).Nonempty := by
  rw [residual,symmDiff_nonempty]
  exact fun h ↦ hi (invariant_dvd hs h.symm)

theorem code_character (hs : 0 < s) (x : ℕ → Bit) (I : Finset ℕ) (m a : ℕ) :
    character (parityCode s x) I (s*m+a) =
      character x (residual s (shift I a)) (s*m) := by
  rw [character_shift,residual,← character_mul]
  simp only [character,parityCode,sign_diff,prod_image
    (Set.injOn_of_injective (rotate_injective hs)),prod_mul_distrib,rotate_start hs]

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.invariant_dvd
#print axioms RokickiConstant.PrimeXor.code_character
