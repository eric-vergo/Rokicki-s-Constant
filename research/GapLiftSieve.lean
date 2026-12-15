/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapStageInput
import research.PrimePairLoss
import research.PrimePairUniform
import research.PrimeTripleMoment

/-! # The quantitative cost of retries at small prime gaps -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open PrimeTupleSelberg PNT

theorem retries : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b →
    (shortCount b (3*n) : ℝ) * log n ≤ C * n * b := by
  obtain ⟨A,hA,hp⟩ := uniformPairLaw_proof
  obtain ⟨B,hB,hl⟩ := pairLossLaw_proof
  have ht : Tendsto (fun n : ℕ ↦ primes (3*n)) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ (show id n ≤ 3*n by simp [id]; omega).trans
      (primes_mono.id_le _)) tendsto_id
  refine ⟨12*A*B, by positivity, ?_⟩
  filter_upwards [ht.eventually hp, prime_at_triple,eventually_gt_atTop 1] with n h hX hn b hb
  let X := primes (3*n)
  have hx : 0 < log n := log_pos (by exact_mod_cast hn)
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (show n ≤ 3*n by omega).trans (primes_mono.id_le _)
  have hxX := log_le_log (by positivity) hnX
  have hs : (shortCount b (3*n) : ℝ) * log n ^ 2 ≤ A*X*∑ d ∈ Ioc 0 b, pairLoss d := by
    have hc := shortCount_bound b (3*n)
    rw [show Icc 1 b = Ioc 0 b by ext i; simp; omega] at hc
    refine (mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ hx.le hxX 2)
      (by positivity) (by positivity)).trans ?_
    rw [Nat.cast_sum, sum_mul, mul_sum]
    exact sum_le_sum fun d hd ↦ h d (mem_Ioc.mp hd).1
  have hh : ∑ d ∈ Ioc 0 b, pairLoss d ≤ B * (2*b) := by
    have hr : (1:ℝ) ≤ b := by exact_mod_cast hb
    have := sqrt_le_iff.mpr (show 0 ≤ (b:ℝ) ∧ (b:ℝ) ≤ (b:ℝ)^2 by constructor <;> nlinarith)
    refine (hl 0 b (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    simp only [Nat.sub_zero]
    linarith
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc,← sq]
  exact hs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hX hA.le) hh (by
    unfold pairLoss; positivity) (by positivity)).trans_eq (by ring))

end RokickiConstant.GapModel
