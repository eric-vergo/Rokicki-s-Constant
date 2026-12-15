/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandGlobalTargets
import research.PrimeLagBandPartition

/-! # Splitting an assignment of local events among the bands -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m y : ℕ}

def restrictBand (e : ↥(allPrimes y) → Label m) (j : Fin (y+1))
    (p : ↥(primes y j.val)) := e ⟨p.val,primes_sub _ _ p.property⟩

theorem restrict_bijective (y m : ℕ) :
    Function.Bijective (restrictBand (y := y) (m := m)) := by
  have he (p : ↥(allPrimes y)) : ∃ j : Fin (y+1), p.val ∈ primes y j.val := by
    have h : p.val ∈ univ.biUnion (fun j : Fin (y+1) ↦ primes y j.val) := by
      rw [prime_band_cover]; exact p.property
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact ⟨j,hj⟩
  choose j hj using he
  constructor
  · intro e f h
    exact funext fun p ↦ congrFun (congrFun h (j p)) ⟨p.val,hj p⟩
  intro f
  refine ⟨fun p ↦ f (j p) ⟨p.val,hj p⟩,?_⟩
  funext i p
  suffices ∀ (q : ↥(allPrimes y)) (k : Fin (y+1)) (h : q.val ∈ primes y k.val),
      f k ⟨q.val,h⟩ = f i p ∨ q.val ≠ p.val by
    exact (this ⟨p.val,primes_sub _ _ p.property⟩ _ (hj _)).resolve_right (not_not.mpr rfl)
  intro q k h
  by_cases hq : q.val = p.val
  · left
    have hk : k = i := Fin.ext (same_band h (hq.symm ▸ p.property))
    subst k
    exact congrArg (f i) (Subtype.ext hq)
  exact Or.inr hq

theorem prod_bands (y : ℕ) (f : ℕ → ℝ) :
    ∏ j : Fin (y+1), ∏ p ∈ primes y j.val, f p = ∏ p ∈ allPrimes y, f p := by
  rw [← prod_biUnion (prime_band_disjoint y),prime_band_cover]

theorem restrict_prod (e : ↥(allPrimes y) → Label m) (w : ℕ → Label m → ℝ) :
    ∏ j : Fin (y+1), ∏ p : ↥(primes y j.val), w p.val (restrictBand e j p) =
      ∏ p ∈ allPrimes y, w p (extendLabel e p) := by
  rw [← prod_bands]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← prod_coe_sort (primes y j.val) (fun p ↦ w p (extendLabel e p))]
  exact prod_congr rfl fun p _ ↦ by
    simp only [extendLabel,dif_pos (primes_sub _ _ p.property),restrictBand]

theorem cost_eq (e : ↥(allPrimes y) → Label m) (K : ℝ) :
    ∏ p ∈ allPrimes y, cost K p (extendLabel e p) =
      ∏ p : ↥(allPrimes y), cost K p.val (e p) := by
  rw [← prod_coe_sort (allPrimes y) (fun p ↦ cost K p (extendLabel e p))]
  exact prod_congr rfl fun p _ ↦ by simp only [extendLabel,dif_pos p.property]

end RokickiConstant.MarkedMoments.Lag.Band
