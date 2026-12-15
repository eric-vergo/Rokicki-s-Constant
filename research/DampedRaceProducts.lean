/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceWalsh
import research.DuplicateRaceTargets

/-! # Index lags of products of prime signs -/

open Real Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

noncomputable def digits (m : ℕ) : Bit := rokickiDigit m

theorem normal_digits : rokickiConstant.IsNormal 2 ↔ Normal digits := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq, normal_iff_isNormalSeq]
  have he : (fun n ↦ (digits n).val) = rokickiDigit := by
    funext n
    simp [digits, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (rokickiDigit_le_one n))]
  rw [he]

theorem marked_eq (J : Finset ℕ) (m : ℕ) : marked J m = character digits J m := by
  apply prod_congr rfl
  intro j _
  unfold raceSign digits sign rokickiDigit oddPrime
  split <;> norm_num

theorem abs_character (d : ℕ → Bit) (J : Finset ℕ) (m : ℕ) : |character d J m| = 1 := by
  simp [character, abs_prod, abs_sign]

theorem abs_marked (J : Finset ℕ) (m : ℕ) : |marked J m| = 1 := by
  rw [marked_eq, abs_character]

theorem adjacent (J : Finset ℕ) (m : ℕ) :
    marked J m * marked J (m+1) = character (delta digits) J m := by
  rw [marked_eq, marked_eq, character, character, character, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ ↦ by
    rw [delta, sign_diff, show m+1+j=m+j+1 by omega]

def shift (J : Finset ℕ) (k : ℕ) : Finset ℕ := J.image (k + ·)

theorem marker_shift (J : Finset ℕ) (m k : ℕ) :
    marked J (m+k) = marked (shift J k) m := by
  rw [marked, marked, shift, prod_image (Set.injOn_of_injective (add_right_injective k))]
  simp only [add_assoc]

theorem marker_mul (I J : Finset ℕ) (m : ℕ) :
    marked I m * marked J m = marked (I ∆ J) m := by
  have hu : I ∆ J = (I ∪ J) \ (I ∩ J) := by
    ext
    simp [Finset.mem_symmDiff]
    tauto
  have hi : I ∩ J ⊆ I ∪ J := (inter_subset_left).trans subset_union_left
  have hs : marked (I ∩ J) m ^ 2 = 1 := by rw [← sq_abs, abs_marked, one_pow]
  unfold marked at *
  rw [hu, ← prod_union_inter, ← prod_sdiff hi, mul_assoc, ← sq, hs, mul_one]

theorem shift_distinct {J : Finset ℕ} (hj : J.Nonempty) {i j : ℕ} (hij : i ≠ j) :
    (shift J i ∆ shift J j).Nonempty := by
  rw [symmDiff_nonempty]
  intro he
  have hmax (a b : ℕ) (h : shift J a = shift J b) : a ≤ b := by
    have hx : a + J.max' hj ∈ shift J b := h ▸ mem_image_of_mem (a + ·) (max'_mem J hj)
    obtain ⟨x,hx,he⟩ := mem_image.mp hx
    have := le_max' J x hx
    omega
  exact hij (le_antisymm (hmax i j he) (hmax j i he.symm))

theorem duplicate_marker {J : Finset ℕ} (hj : J.Nonempty)
    {D : ℕ} (hd : 0 < D) {i j : ℕ} (hij : i ≠ j) :
    ∃ I : Finset ℕ, I.Nonempty ∧ duplicate J D i j = marked I := by
  refine ⟨_,shift_distinct hj (show D*i ≠ D*j from
    fun he ↦ hij (Nat.eq_of_mul_eq_mul_left hd he)),?_⟩
  funext m
  rw [duplicate, marker_shift J m, marker_shift J m, marker_mul]

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.duplicate_marker
