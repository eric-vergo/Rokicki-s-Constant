/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitSignedTargets
import research.DigitTurnLimit
import research.DigitTurnShift
import research.SparseWalsh
import research.PrimeXorBlockSource
import research.PrimeXorParityLimit

/-! # Which signed angular products characterize all normal binary streams? -/

open Filter Topology Finset
namespace RokickiConstant.Angular
open GapWords DampedRace PrimeXor

theorem signedProductLaw_proof : signedProductLaw := by
  intro x J hj r hr hr'
  exact turnProductLaw_proof (fun n ↦ sign (x n)) (fun _ ↦ (abs_sign _).le) J hj r hr hr'

theorem signed_limit (x : ℕ → Bit) {J : Finset ℕ} (hj : 0 ∈ J) :
    Tendsto (productMode (signedSeries x) J) (𝓝[<] 1) (𝓝 0) ↔
      Tendsto (bias x J) atTop (𝓝 0) := by
  have hb (n : ℕ) : |character x J n - 0| ≤ 1 := by rw [sub_zero,abs_character]
  have ht := turnLimitLaw_proof (fun n ↦ sign (x n)) (fun _ ↦ (abs_sign _).le) J hj 0 hb
  rw [Complex.ofReal_zero] at ht
  exact ht

theorem signedOrderLaw_proof : signedOrderLaw := by
  intro S
  constructor
  · intro hs x
    let T := {k | k ∈ S ∧ 2 ≤ k}
    have ht : meetsMultiples T := by
      intro d hd
      obtain ⟨k,hk,hp,hdiv⟩ := hs (2*d) (by omega)
      exact ⟨k,⟨hk,le_trans (by omega : 2 ≤ 2*d) (Nat.le_of_dvd hp hdiv)⟩,hp,
        dvd_trans (dvd_mul_left _ _) hdiv⟩
    rw [sparseLaw_proof T ht x]
    constructor
    · intro h J hj h₂ hS
      exact (signed_limit x hj).mpr (h J ⟨0,hj⟩ ⟨hS,h₂⟩)
    · intro h J hj hT
      change productMean (fun i ↦ sign (x i)) J 0
      apply include_translates hj
      intro I hi hc
      exact (signed_limit x hi).mp (h I hi (by rw [hc]; exact hT.2) (by rw [hc]; exact hT.1))
  · intro h d hd
    by_contra hu
    obtain ⟨y,hy⟩ := blockSourceLaw_proof (2*d) (by omega)
    apply parity_not_normal (by omega) hy
    apply (h _).mpr
    intro J hj h₂ hS
    apply (signed_limit _ hj).mpr
    apply parity_bias_zero (by omega) hy
    exact fun hdiv ↦ hu ⟨J.card,hS,by omega,dvd_trans (dvd_mul_left _ _) hdiv⟩

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.signedProductLaw_proof
#print axioms RokickiConstant.Angular.signedOrderLaw_proof
