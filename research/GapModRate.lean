/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModCharge

/-! # Packing full blocks between the two types of short-gap charges -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod.Plan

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

variable {Q : ℕ → ℕ} {θ : ℝ} {N : ℕ} (P : Plan Q θ N)

private lemma count_edits (d : ℕ → ℕ) {n b : ℕ}
    (_hn : 0 < n) (hw : criticalWidth (2*n) ≤ n) (hb : ∀ i ∈ Ico n (2*n), P.charge i ≤ b) :
    edits (P.seq d) primes n * width θ n ≤ n + width θ n +
      2 * shortCount b (3*n) * width θ n := by
  classical
  let I := Ico n (2*n)
  let J := I.filter fun i ↦ P.seq d i ≠ primes i ∧ ¬exceptional θ P.charge i
  let U := I.filter fun i ↦ step primes (i-1) ≤ P.charge i
  let V := I.filter fun i ↦ step primes (aim θ i) ≤ P.charge i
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
    refine card_le_card_of_injOn _ ?_ (Set.injOn_of_injective (aim_mono P.lt).injective)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha := (mem_Ico.mp hi).2
    have := (width_cap P.nonneg i).trans ((critical_mono ha.le).trans hw)
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold aim; omega),he.trans (hb _ hi)⟩
  have hj : J.card * width θ n ≤ n+width θ n := by
    apply packing (filter_subset ..)
    intro i hi j hj hij
    obtain ⟨hi,hi',he⟩ := mem_filter.mp hi
    obtain ⟨_,hj',he'⟩ := mem_filter.mp hj
    exact (Nat.add_le_add_left (width_mono P.lt (mem_Ico.mp hi).1) i).trans
      (P.spacing d i j hi' he hj' he' hij)
  have he : edits (P.seq d) primes n ≤ (J ∪ (U ∪ V)).card := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,hx⟩ := mem_filter.mp hi
    by_cases hw : exceptional θ P.charge i
    · apply mem_union_right
      rcases hw with hw|hw
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,hw⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,hx,hw⟩)
  have := card_union_le J (U ∪ V)
  have := card_union_le U V
  have h₁ := Nat.mul_le_mul_right (width θ n)
    (show edits (P.seq d) primes n ≤ J.card + 2*shortCount b (3*n) by omega)
  rw [add_mul] at h₁
  omega

lemma rate (d : ℕ → ℕ) {c : ℝ} (hc : log 2 / (1-θ) < c) :
    ∀ᶠ n : ℕ in atTop, edits (P.seq d) primes n * log (log n) ≤ c*n := by
  obtain ⟨e,hd,hd'⟩ := exists_between hc
  let δ := (c-e)/3
  have hδ : 0 < δ := by unfold δ; linarith
  filter_upwards [tiny_short P.tiny_charge hδ,width_le_shell,eventually_gt_atTop 1,width_lower P.lt hd,
    loglog_grows.eventually_gt_atTop 0,critical_budget 1 0 δ hδ] with n hu hl hn hw hy hg
  obtain ⟨b,hb,hs⟩ := hu
  have h₁ : log (log n) ≤ δ*n := by
    simpa using hg.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) hδ.le)
  have h₂ : (edits (P.seq d) primes n:ℝ)*width θ n ≤ n+(width θ n:ℝ) +
      2*shortCount b (3*n)*width θ n := by
    exact_mod_cast P.count_edits d (by omega) hl hb
  have hL : 0 < (width θ n:ℝ) := by exact_mod_cast width_pos P.lt n
  apply le_of_mul_le_mul_right _ hL
  have hh := mul_le_mul_of_nonneg_right h₂ hy.le
  have hv := mul_le_mul_of_nonneg_right hs hL.le
  have hm := mul_le_mul_of_nonneg_right h₁ hL.le
  unfold δ at hv hm
  linarith only [hh,hv,hm,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]

end MovingMod.Plan

end RokickiConstant.GapModel
