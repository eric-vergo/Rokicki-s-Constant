/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitRawWeakTargets
import research.DigitPrimeRaw
import research.DigitWeak
import research.DigitSigned

/-! # Weak angular convergence from a single order and a dyadic separation -/

open Filter Topology Finset
namespace RokickiConstant.Angular
open DampedRace

theorem rawWeakLaw_proof : rawWeakLaw := by
  intro m hm h
  apply angularWeakLaw_proof.mpr
  intro d hd
  have hp := primeDescentLaw_proof m hm h 2 (by decide) hm
  rw [digitSeries_eq_raw] at hp
  have hne : 0 ∉ ({d} : Finset ℕ) := by simp [hd.ne]
  have he := (rawOrder_iff digits (by decide : 0 < 2)).mp hp {0,d} (by simp [hne])
  change productMean (fun i ↦ 2 * rawBit digits i) {0,d} 1 at he
  rw [scale_mean] at he
  norm_num [productMean,lagProductMean,lagDigit,prod_insert hne,rawBit_digits,hne] at he ⊢
  exact he

theorem dyadicOrderLaw_proof : dyadicOrderLaw := by
  constructor
  · exact primeRawLaw_proof dyadicOrders fun k ↦ ⟨2^k,⟨k,rfl⟩,Nat.lt_two_pow_self.le⟩
  · intro h
    obtain ⟨n,⟨k,rfl⟩,_,hd⟩ := (signedOrderLaw_proof dyadicOrders).mpr h 3 (by decide)
    exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.rawWeakLaw_proof
#print axioms RokickiConstant.Angular.dyadicOrderLaw_proof
