/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarryShiu

/-! # Packing disjoint right exits of residue strings -/

open Finset
namespace RokickiConstant.GapCarry

/-- Strings ending immediately before a departure cannot overlap. -/
theorem runExit_separated {n m L : ℕ} (hn : runExit n L) (hm : runExit m L)
    (hlt : n < m) : n + L + 1 < m := by
  by_contra! h
  apply hn.2
  have hj := hm.1 (n + L + 1 - m) (by omega)
  rwa [Nat.add_sub_of_le h] at hj

open scoped Classical in
/-- Each complete exit in the first N primes accounts for L+1 different
class-one primes, disjoint from those accounted for by all other exits. -/
theorem card_runExit_mul_le (N L : ℕ) :
    #{n ∈ range N | n + L < N ∧ runExit n L} * (L + 1) ≤
      #{n ∈ range N | Nat.nth Nat.Prime n ≡ 1 [MOD 2^L]} := by
  classical
  rw [← card_range (n := L + 1), ← card_product]
  apply card_le_card_of_injOn (fun u : ℕ × ℕ ↦ u.1 + u.2)
  · rintro ⟨n,j⟩ h
    simp only [mem_coe, mem_product, mem_filter, mem_range] at h ⊢
    exact ⟨by omega,h.1.2.2.1 j (by omega)⟩
  · rintro ⟨n,j⟩ hn ⟨m,k⟩ hm h
    simp only [mem_coe, mem_product, mem_filter, mem_range] at hn hm
    change n + j = m + k at h
    rcases lt_trichotomy n m with hh | rfl | hh
    · have := runExit_separated hn.1.2.2 hm.1.2.2 hh
      omega
    · simp_all
    · have := runExit_separated hm.1.2.2 hn.1.2.2 hh
      omega

open scoped Classical in
/-- Disjoint height windows give distinct right exits when each contains
a congruent string and a later prime outside its class. -/
theorem boxes_le_card_runExit (X H T L : ℕ)
    (h : ∀ j < T, ∃ s t, X + j * H ≤ Nat.nth Nat.Prime s ∧
      Nat.nth Nat.Prime t < X + (j+1) * H ∧ s + L + 1 ≤ t ∧
      (∀ i < L+1, Nat.nth Nat.Prime (s+i) ≡ 1 [MOD 2^L]) ∧
      ¬ Nat.nth Nat.Prime t ≡ 1 [MOD 2^L]) :
    T ≤ #{n ∈ range (X+T*H) | X ≤ Nat.nth Nat.Prime (n+L) ∧
      Nat.nth Nat.Prime (n+L) < X+T*H ∧ runExit n L} := by
  classical
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hex (j : ℕ) (hj : j < T) : ∃ n, X+j*H ≤ Nat.nth Nat.Prime (n+L) ∧
      Nat.nth Nat.Prime (n+L) < X+(j+1)*H ∧ runExit n L := by
    obtain ⟨s,t,hs,ht,hst,hb,hd⟩ := h j hj
    obtain ⟨n,hn,hn',he⟩ := exists_runExit_between hst hb hd
    exact ⟨n,hs.trans (hp.monotone (by omega)), (hp hn').trans ht,he⟩
  let f (j : ℕ) := if hj : j < T then (hex j hj).choose else 0
  have hf (j : ℕ) (hj : j < T) := (hex j hj).choose_spec
  rw [← card_range (n := T)]
  apply card_le_card_of_injOn f
  · intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨ha,hb,he⟩ := hf j hj'
    simp only [f, dite_eq_left hj', mem_coe, mem_filter, mem_range, card_range]
    have hbound := Nat.mul_le_mul_right H (show j+1 ≤ T from hj')
    have hidx : (hex j hj').choose + L ≤ Nat.nth Nat.Prime ((hex j hj').choose + L) := hp.id_le _
    exact ⟨by omega,by omega,by omega,he⟩
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only [f, dite_eq_left hi', dite_eq_left hj'] at he
    obtain ⟨ia,ib,_⟩ := hf i hi'
    obtain ⟨ja,jb,_⟩ := hf j hj'
    rw [he] at ia ib
    rcases lt_trichotomy i j with hh | hh | hh
    · have := Nat.mul_le_mul_right H (show i+1 ≤ j from hh)
      omega
    · exact hh
    · have := Nat.mul_le_mul_right H (show j+1 ≤ i from hh)
      omega

end RokickiConstant.GapCarry
