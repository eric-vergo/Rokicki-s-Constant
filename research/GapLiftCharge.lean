/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftWheelTargets

/-! # Counting full blocks across changes of modulus -/

open Filter Finset Real
namespace RokickiConstant.GapModel

theorem critical_mono : Monotone criticalWidth := by
  obtain ⟨P,h⟩ := critical_plan 1 0 one_pos
  rw [← h]
  exact P.mono

theorem critical_pos (i : ℕ) : 0 < criticalWidth i := Nat.succ_pos _

private theorem separate_count {n L : ℕ} (hl : 0 < L) {S : Finset ℕ}
    (hs : S ⊆ Ico n (2*n)) (h : ∀ i ∈ S, ∀ k ∈ S, i < k → i+L ≤ k) :
    S.card*L ≤ n+L := by
  have ht (i) (hi : i ∈ S) (k) (hk : k ∈ S) (hik : i < k) :
      (i-n)/L < (k-n)/L := by
    have := h i hi k hk hik
    have := mem_Ico.mp (hs hi)
    have hh : ((i-n)+L)/L ≤ (k-n)/L := Nat.div_le_div_right (show (i-n)+L ≤ k-n by omega)
    rwa [Nat.add_div_right _ hl] at hh
  have hc : S.card ≤ (range (n/L+1)).card := by
    refine card_le_card_of_injOn (fun i ↦ (i-n)/L) ?_ ?_
    · intro i hi
      have := mem_Ico.mp (hs hi)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    intro i hi k hk he
    exact le_antisymm (le_of_not_gt fun h ↦ (ht _ hk _ hi h).ne he.symm)
      (le_of_not_gt fun h ↦ (ht _ hi _ hk h).ne he)
  rw [card_range] at hc
  refine (Nat.mul_le_mul_right L hc).trans ?_
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem charge_count {H x : ℕ → ℕ} (h : blocks H x) {n b : ℕ} (hn : 0 < n)
    (hl : criticalWidth (2*n) ≤ n) (hb : ∀ i ∈ Ico n (2*n), H i ≤ b) :
    edits x primes n * criticalWidth n ≤ n + criticalWidth n +
      2 * shortCount b (3*n) * criticalWidth n := by
  classical
  let I := Ico n (2*n)
  let J := I.filter fun i ↦ x i ≠ primes i ∧ ¬charged H i
  let U := I.filter fun i ↦ step primes (i-1) ≤ H i
  let V := I.filter fun i ↦ step primes (i+criticalWidth i-1) ≤ H i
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
    have ht : StrictMono (fun i ↦ i+criticalWidth i-1) := by
      intro i j hij
      have := critical_mono hij.le
      have := critical_pos i
      dsimp; omega
    refine card_le_card_of_injOn _ ?_ (Set.injOn_of_injective ht.injective)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have := mem_Ico.mp hi
    have := critical_mono (mem_Ico.mp hi).2.le
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),he.trans (hb _ hi)⟩
  have hj : J.card * criticalWidth n ≤ n + criticalWidth n := by
    apply separate_count (critical_pos _) (filter_subset ..)
    intro i hi k hk hik
    obtain ⟨hh,he,hu⟩ := mem_filter.mp hi
    obtain ⟨_,he',hu'⟩ := mem_filter.mp hk
    obtain ⟨a,ha,hf⟩ := (h k he').resolve_left hu'
    have hia : i < a := lt_of_not_ge fun h ↦ hu (hf _ (mem_Ico.mpr ⟨h,hik⟩) he)
    have := critical_mono ((mem_Ico.mp hh).1.trans hia.le)
    omega
  have he : edits x primes n ≤ (J ∪ (U ∪ V)).card := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,hx⟩ := mem_filter.mp hi
    by_cases hw : charged H i
    · apply mem_union_right
      rcases hw with hw|hw
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,hw⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hh,hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,hx,hw⟩)
  have := card_union_le J (U ∪ V)
  have := card_union_le U V
  have h₁ := Nat.mul_le_mul_right (criticalWidth n)
    (show edits x primes n ≤ J.card + 2*shortCount b (3*n) by omega)
  rw [Nat.add_mul] at h₁
  omega

end RokickiConstant.GapModel
