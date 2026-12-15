/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnExpansion

/-! # The coefficient formula for distinct offsets -/

open Filter Topology Finset Real
namespace RokickiConstant.Angular

theorem amplitude_product (a : ℕ → ℝ) (r : ℝ) (n : ℕ) (J : Finset ℕ) (hj : 0 ∈ J) :
    amplitude a r n (J.erase 0).toList =
      r^(J.card + ∑ u ∈ J, u) * ((∏ u ∈ J, a (n+u)) * (r^J.card)^n) := by
  rw [amplitude,List.map_cons,List.prod_cons,prod_map_toList,
    mul_prod_erase J (fun u ↦ a (n+u) * r^(n+u+1)) hj,
    prod_mul_distrib,prod_pow_eq_pow_sum,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← pow_mul]
  rw [show J.card * n + (∑ u ∈ J, u) + J.card * 1 =
    (J.card + ∑ u ∈ J, u) + J.card * n by omega,pow_add]
  ring

theorem turnProductLaw_proof : turnProductLaw := by
  intro a ha J hj r hr hr'
  rw [productMode,expansion ha hr hr']
  simp_rw [amplitude_product a r _ J hj,show ∀ k, wave k 0 = 1 by simp [wave],mul_one]
  rw [← Complex.ofReal_tsum,tsum_mul_left,← Complex.ofReal_mul,mul_assoc]

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.turnProductLaw_proof
