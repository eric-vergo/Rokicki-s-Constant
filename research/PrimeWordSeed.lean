/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordTriples
import research.PrimeWordBudget

/-! # Six triple prefixes survive away from marked neighborhoods -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

noncomputable def good (n k : ℕ) (S : Finset (Fin k → Fin 2)) :=
  (starts n k).filter fun i ↦ primeBlock k i ∈ S

theorem good_near {n k i j L : ℕ} {S : Finset (Fin k → Fin 2)}
    (hi : i ≤ 2*n+1-k+L) (hj : n ≤ j) (hl : j ≤ i+L) (hr : i ≤ j+L)
    (hu : i ∉ marked (bad n k S) L) : j ∈ good n k S := by
  have he : 2*n+1-k ∈ bad n k S := mem_insert_self _ _
  have hj' : i+L < 2*n+1-k := by
    by_contra! hh
    exact hu (mark he hh hi)
  have hs : j ∈ starts n k := mem_Ico.mpr (by omega)
  refine mem_filter.mpr ⟨hs,?_⟩
  by_contra h
  exact hu (mark (mem_insert_of_mem (mem_filter.mpr ⟨hs,h⟩)) hl hr)

private theorem witness {n k q L a d : ℕ} {S : Finset (Fin k → Fin 2)}
    (hd : 0 < d) (hk : 3 ≤ k) (hl : k ≤ L) (hq : q ≤ L)
    (hc : 2*(marked (bad n k S) L).card < lagCount n d a) :
    ∃ i : ℕ, q ≤ i ∧ i+q ≤ 3*n ∧ (∀ x, i-q ≤ x → x ≤ i+q → x ∈ good n k S) ∧
      rokickiDigit i = a ∧ rokickiDigit (i+d) = a := by
  let r := 2*n+1-k
  let M := marked (bad n k S) L
  have hs : Ico r (r+q) ⊆ M := by
    intro j hj
    rw [mem_Ico] at hj
    exact mark (i := r) (mem_insert_self _ _) (by omega) (by omega)
  have hq' : q ≤ M.card := by simpa using card_le_card hs
  have hle : (Ico n (n+q) ∪ M).card < lagCount n d a := by
    refine lt_of_le_of_lt (card_union_le _ _) (lt_of_le_of_lt ?_ hc)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left]
    change q+M.card ≤ 2*M.card
    omega
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card hle
  obtain ⟨hi,hx,hy⟩ := mem_filter.mp hi
  rw [mem_Ico] at hi
  rw [mem_union,not_or,mem_Ico] at hi'
  have hg (x : ℕ) (ha : i-q ≤ x) (hb : x ≤ i+q) : x ∈ good n k S :=
    good_near (by omega) (by omega) (by omega) (by omega) hi'.2
  have hh := (mem_Ico.mp (mem_filter.mp (hg (i+q) (by omega) le_rfl)).1).2
  exact ⟨i,by omega,by omega,hg,hx,hy⟩

theorem six_seed {n k q L : ℕ} {S : Finset (Fin k → Fin 2)} {E : ℝ}
    (hk : 3 ≤ k) (hl : k ≤ L) (hq : q ≤ L)
    (heq : 2*E < q) (he : ∀ x ≤ 3*n, |Switch.lead x| ≤ E)
    (hc : ∀ d : ℕ, 0 < d → d ≤ 2 → ∀ a : ℕ, a ≤ 1 →
      2*(marked (bad n k S) L).card < lagCount n d a) :
    6 ≤ ((good n k S).image (primeBlock 3)).card := by
  apply six_card
  · intro a ha
    obtain ⟨i,hi,hi',hg,hx,hy⟩ :=
      witness (by decide : 0 < 1) hk hl hq (hc 1 (by decide) (by decide) a ha)
    exact ends ha heq he hi hi' hg hx hy
  · intro a ha
    obtain ⟨i,_,_,hg,hx,hy⟩ :=
      witness (by decide : 0 < 2) hk hl hq (hc 2 (by decide) le_rfl a ha)
    exact ⟨_,rokickiDigit_le_one (i+1),mem_image.mpr
      ⟨i,hg i (by omega) (by omega),by rw [triple,hx,hy]⟩⟩

end RokickiConstant.MarkedMoments.Lag.Words
