/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandAtom

/-! # One Euler factor per collected divisibility test -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ} {q y d r : ℕ}

theorem euler_ratio (hb : ∀ p ∈ B, Nat.Prime p) :
    euler B = (period B:ℝ)/(period B).totient := by
  rw [euler_formula hb,period_totient hb,period,Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
  exact congrArg (_ / ·) (prod_congr rfl fun p h ↦ by
    rw [Nat.cast_sub (hb _ h).one_le,Nat.cast_one])

private theorem sum_diag (h : Squarefree q) :
    ∑ t ∈ q.divisors, diagonalMass t = (q:ℝ)/q.totient := by
  have hp (p) (h : p ∈ q.primeFactors) := Nat.prime_of_mem_primeFactors h
  have he : period q.primeFactors = q := Nat.prod_primeFactors_of_squarefree h
  simpa only [he] using (euler_divisors hp).symm.trans (euler_ratio hp)

private theorem budget (hq : Squarefree q) (hd : d ∣ q) :
    ∑ t ∈ (q/d).divisors, (d:ℝ)/d.totient * diagonalMass t = (q:ℝ)/q.totient := by
  have he := Nat.mul_div_cancel' hd
  obtain ⟨hc,_,hs⟩ := Nat.squarefree_mul_iff.mp (he.symm ▸ hq : Squarefree (d*(q/d)))
  rw [← mul_sum,sum_diag hs,div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul,
    ← Nat.totient_mul hc,he]

private theorem beta_abs (hr : Squarefree r) (hd : d ∣ r) :
    |beta r d| = (d:ℝ)/d.totient * diagonalMass (r/d) := by
  have he := Nat.mul_div_cancel' hd
  obtain ⟨hc,h₁,hs⟩ := Nat.squarefree_mul_iff.mp (he.symm ▸ hr : Squarefree (d*(r/d)))
  rw [beta,abs_div,abs_mul,abs_mu h₁,one_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.totient),diagonalMass_squarefree hs,
    div_mul_div_comm,mul_one,← Nat.cast_mul,← Nat.totient_mul hc,he]

theorem divisorExpansion_proof : divisorExpansion := by
  intro y hy
  have hy' : 1 ≤ y := by omega
  refine ⟨collect_divisors hy',fun d hd ↦ ?_⟩
  let P := period (allPrimes y)
  have hp : Squarefree P := period_squarefree all_prime
  have h := member_mod hd
  have he : d ∣ P := h.2.2.2
  rw [divWeight,euler_ratio all_prime,← budget hp he]
  refine (abs_sum_le_sum_abs ..).trans (sum_injection (fun r ↦ r/d) ?_ ?_ ?_ ?_)
  · intro r hr
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    have hv := (member_mod (support_mem hy' hr)).2.2.2
    refine Nat.mem_divisors.mpr ⟨?_,(hp.squarefree_of_dvd (Nat.div_dvd_of_dvd he)).ne_zero⟩
    rw [← Nat.mul_dvd_mul_iff_left h.1,Nat.mul_div_cancel' ht,Nat.mul_div_cancel' he]
    exact hv
  · intro r hr t ht heq
    exact (Nat.mul_div_cancel' (mem_filter.mp hr).2).symm.trans
      ((congrArg (d * ·) heq).trans (Nat.mul_div_cancel' (mem_filter.mp ht).2))
  · exact fun t _ ↦ mul_nonneg (by positivity) (diagonalMass_nonneg _)
  intro r hr
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  exact (beta_abs (member_mod (support_mem hy' hr)).2.2.1 ht).le

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.divisorExpansion_proof
