/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSamples

/-! # Comparing actual prime samples with one complete unit anchor -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem compare_anchors {k y H Q Y Z : ℕ} (hy : 2 ≤ y) (hq : (y^42)^k ≤ Q)
    (hl : Q < Y) (hh : H ≤ Y) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hv : ∀ m ∈ squarefreeRange Q, primeDiscrepancy Y Z m (E m))
    (a : Fin k → ℕ) (ha : ∀ i, a i ≤ H) (right : Bool) :
    |(∑ p ∈ intervalPrimes Y Z, ∏ i, clipped y Y Z (offset right p (a i))) -
        (intervalPrimes Y Z).card * anchorMean y a| ≤
      euler (allPrimes y)^k *
        ((∑ m ∈ squarefreeRange Q, (divisorsCount m:ℝ)^k * E m) + 2 * H * (y^42:ℝ)^k) := by
  have hu := (euler_pos (B := allPrimes y) all_prime).le
  rw [prime_expand hy,anchor_expand hy,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := euler (allPrimes y)^k *
    ∑ d ∈ tupleModuli y k, (E (commonModulus d) + 2*(H:ℝ))) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hm := common_mem hq hd
    have hlt := (sf_mem hm).2.1.trans_lt hl
    rw [mul_left_comm (↑(intervalPrimes Y Z).card : ℝ),← mul_sub,abs_mul]
    exact mul_le_mul (tuple_bound hy hd) (pulseComparison_proof _ all_prime k H Y Z hh
      a d ha (common_dvd hd) hlt _ (hE _) (hv _ hm) right) (abs_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2*(H:ℝ))]
  exact add_le_add (tupleCost_proof y k Q hq E hE)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast tuple_card y k) (by positivity))

theorem anchorComparison_proof : anchorComparison := by
  intro k y H Q Y Z hy hq hl hh E hE hv a ha right
  rw [← euler_formula all_prime]
  refine (compare_anchors hy hq hl hh E hE hv a ha right).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ (show k ≤ 2*k by omega)) ?_
  · exact one_le_prod fun p hp ↦ le_add_of_nonneg_right (g_bound (all_prime p hp)).1
  exact add_nonneg (sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hE m)) (by positivity)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.compare_anchors
#print axioms RokickiConstant.MarkedMoments.Lag.Band.anchorComparison_proof
