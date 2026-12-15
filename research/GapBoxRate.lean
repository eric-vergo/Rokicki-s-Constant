/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxWidth

/-! # Product-rate edit bound from disjoint blocks and two short-gap costs -/

open Filter Finset Real
namespace RokickiConstant.GapModel
namespace Box

def exceptional (B : ℕ) (H : ℕ → ℕ) (i : ℕ) :=
  step primes (i-1) ≤ H i ∨ step primes (aim B i) ≤ H i

/-- Any two ordinary edits enclose at least one complete block. -/
def spaced (B : ℕ) (H x : ℕ → ℕ) :=
  ∀ i j, x i ≠ primes i → ¬exceptional B H i →
    x j ≠ primes j → ¬exceptional B H j → i < j → i + width B i ≤ j

private lemma packing {J : Finset ℕ} {L n : ℕ} (hs : J ⊆ Ico n (2*n))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i < j → i+L ≤ j) : J.card*L ≤ n+L := by
  let f := fun i ↦ Ico i (i+L)
  have hh : (J : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp hk'
    have := hd i hi j hj
    have := hd j hj i hi
    omega
  have hu : J.biUnion f ⊆ Ico n (2*n+L) := by
    intro k hk
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hk
    have := mem_Ico.mp (hs hi)
    have := mem_Ico.mp hh
    exact mem_Ico.mpr (by omega)
  have := card_le_card hu
  rw [card_biUnion hh] at this
  simpa [f,Nat.card_Ico,show 2*n+L-n=n+L by omega] using this

variable {B : ℕ} {H x : ℕ → ℕ}

private lemma count_edits (hB : 2 < B) (h : spaced B H x) {n b : ℕ}
    (hn : 0 < n) (hw : criticalWidth (2*n) ≤ n) (hb : ∀ i ∈ Ico n (2*n), H i ≤ b) :
    edits x primes n * width B n ≤ n + width B n +
      2 * shortCount b (3*n) * width B n := by
  classical
  let I := Ico n (2*n)
  let J := I.filter fun i ↦ x i ≠ primes i ∧ ¬exceptional B H i
  let U := I.filter fun i ↦ step primes (i-1) ≤ H i
  let V := I.filter fun i ↦ step primes (aim B i) ≤ H i
  have hu : U.card ≤ shortCount b (3*n) := by
    refine card_le_card_of_injOn (fun i ↦ i-1) ?_ ?_
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),he.trans (hb _ hi)⟩
    intro i hi j hj he
    have := mem_Ico.mp (mem_filter.mp hi).1
    have := mem_Ico.mp (mem_filter.mp hj).1
    dsimp at he; omega
  have hv : V.card ≤ shortCount b (3*n) := by
    refine card_le_card_of_injOn _ ?_ (Set.injOn_of_injective (aim_mono B).injective)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha := (mem_Ico.mp hi).2
    have := (width_le hB i).trans ((critical_mono ha.le).trans hw)
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold aim; omega),he.trans (hb _ hi)⟩
  have hj : J.card * width B n ≤ n+width B n := by
    apply packing (filter_subset ..)
    intro i hi j hj hij
    obtain ⟨hi,hi',he⟩ := mem_filter.mp hi
    obtain ⟨_,hj',he'⟩ := mem_filter.mp hj
    exact (Nat.add_le_add_left (width_mono B (mem_Ico.mp hi).1) i).trans
      (h i j hi' he hj' he' hij)
  have he : edits x primes n ≤ (J ∪ (U ∪ V)).card := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,hx⟩ := mem_filter.mp hi
    by_cases hw : exceptional B H i
    · apply mem_union_right
      rcases hw with hw|hw
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,hw⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,hx,hw⟩)
  have := card_union_le J (U ∪ V)
  have := card_union_le U V
  have h₁ := Nat.mul_le_mul_right (width B n)
    (show edits x primes n ≤ J.card + 2*shortCount b (3*n) by omega)
  rw [add_mul] at h₁
  omega

lemma rate (hB : 2 < B) (ht : tinyCap H) (hi : spaced B H x) {c : ℝ} (hc : log B < c) :
    ∀ᶠ n : ℕ in atTop, edits x primes n * log (log n) ≤ c*n := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  let δ := (c-d)/3
  have hδ : 0 < δ := by unfold δ; linarith
  filter_upwards [tiny_short ht hδ,width_le_shell,eventually_gt_atTop 1,width_lower hB hd,
    loglog_grows.eventually_gt_atTop 0,critical_budget 1 0 δ hδ] with n hu hl hn hw hy hg
  obtain ⟨b,hb,hs⟩ := hu
  have h₁ : log (log n) ≤ δ*n := by
    simpa using hg.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) hδ.le)
  have h₂ : (edits x primes n:ℝ)*width B n ≤ n+(width B n:ℝ) +
      2*shortCount b (3*n)*width B n := by
    exact_mod_cast count_edits hB hi (by omega) hl hb
  have hL : 0 < (width B n:ℝ) := by exact_mod_cast width_pos B n
  apply le_of_mul_le_mul_right _ hL
  have hh := mul_le_mul_of_nonneg_right h₂ hy.le
  have hv := mul_le_mul_of_nonneg_right hs hL.le
  have hm := mul_le_mul_of_nonneg_right h₁ hL.le
  unfold δ at hv hm
  linarith only [hh,hv,hm,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]

end Box

end RokickiConstant.GapModel
