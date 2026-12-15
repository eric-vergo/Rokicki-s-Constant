/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitSigned
import research.DigitProfile

/-! # Normality of ρ from products of the original series after centering -/

open Filter Topology Finset Real
namespace RokickiConstant.Angular
open DampedRace

theorem primeSigned_eq {z : ℂ} (hz : ‖z‖ < 1) : primeSigned z = signedSeries digits z := by
  have he (i : ℕ) : (sign (digits i) : ℂ) * z^(i+1) =
      z * z^i - 2 * ((rokickiDigit i : ℂ) * z^(i+1)) := by
    have hbit : rokickiDigit i = 0 ∨ rokickiDigit i = 1 := by
      have := rokickiDigit_le_one i
      omega
    rcases hbit with hh|hh <;> simp [sign,digits,hh,pow_succ] <;> ring
  have hg := summable_geometric_of_norm_lt_one hz
  have hd := (summable_digitSeries_iff z).mpr hz
  unfold primeSigned signedSeries digitSeries
  simp_rw [he]
  rw [(hg.mul_left z).tsum_sub (hd.mul_left 2),hg.tsum_mul_left,hd.tsum_mul_left,
    tsum_geometric_of_norm_lt_one hz,div_eq_mul_inv]

theorem productMode_congr {F H : ℂ → ℂ} (he : ∀ z : ℂ, ‖z‖ < 1 → F z = H z)
    (J : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    productMode F J r = productMode H J r := by
  have h (θ : ℝ) : F (r * Complex.exp (θ * Complex.I)) = H (r * Complex.exp (θ * Complex.I)) :=
    he _ ((radial_norm hr _).trans_lt hr')
  have ht (L : List ℕ) (t : ℝ) : turnProduct F r L t = turnProduct H r L t := by
    induction L generalizing t with
    | nil => rw [turnProduct,turnProduct,h]
    | cons u L ih => simp_rw [turnProduct,h,ih]
  rw [productMode,productMode,ht]

theorem primeSignedLaw_proof : primeSignedLaw := by
  intro S hs
  rw [normal_digits,(signedOrderLaw_proof S).mp hs digits]
  have he (J : Finset ℕ) : productMode primeSigned J =ᶠ[𝓝[<] 1] productMode (signedSeries digits) J := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r hr' hr
    exact productMode_congr (fun _ hz ↦ primeSigned_eq hz) J (show 0 < r from hr).le hr'
  exact ⟨fun h J hj hd hS ↦ (h J hj hd hS).congr' (he J).symm,
    fun h J hj hd hS ↦ (h J hj hd hS).congr' (he J)⟩

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.primeSigned_eq
#print axioms RokickiConstant.Angular.primeSignedLaw_proof
