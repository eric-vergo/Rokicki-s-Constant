/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitRawBridge
import research.PrimeXorBlockSource
import research.PrimeXorParityLimit

/-! # Unbounded orders characterize normality for uncentered products -/

open Filter Topology Finset
namespace RokickiConstant.Angular
open GapWords DampedRace PrimeXor

theorem rawClassificationLaw_proof : rawClassificationLaw := by
  intro S
  constructor
  · intro hS x
    constructor
    · intro hx m _ hm'
      apply (rawOrder_iff x (by omega : 0 < m)).mpr
      intro J _
      exact raw_of_bias fun I _ hi ↦ (normal_iff_bias x).mp hx I hi
    · intro h
      apply normal_of_raw
      intro j
      obtain ⟨m,hm,hj⟩ := hS (j+2)
      obtain ⟨l,hl,hml⟩ := hS (m+1)
      have ht (n : ℕ) (hn : n ∈ S) (hn' : 2 ≤ n) :=
        (rawOrder_iff x (by omega : 0 < n)).mp (h n hn hn')
      exact Raw.twoOrderLaw_proof _ (twice_bounds x) m l (by omega) (by omega)
        (ht m hm (by omega)) (ht l hl (by omega)) j (by omega)
  · intro h k
    by_contra hu
    obtain ⟨y,hy⟩ := blockSourceLaw_proof (k+2) (by omega)
    apply parity_not_normal (by omega) hy
    apply (h _).mpr
    intro m hm hm'
    apply (rawOrder_iff _ (by omega : 0 < m)).mpr
    intro J hJ
    apply raw_of_bias
    intro I hI hi
    apply parity_bias_zero (by omega) hy
    intro hd
    have hs := Nat.le_of_dvd (card_pos.mpr hi) hd
    have hi' := card_le_card hI
    exact hu ⟨m,hm,by omega⟩

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.rawClassificationLaw_proof
