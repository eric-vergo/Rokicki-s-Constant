/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import research.PrimeTupleGoodKernel
import research.LeastNonresidueSmallSieve

/-! # A uniform finite sieve for primes in an arithmetic progression -/

open Finset Real
namespace RokickiConstant.LeastNonresidueSieve
open PrimeTupleSelberg

private noncomputable def weightAP (a M q : ℕ) (x : ZMod q) : ℝ :=
  if (a : ZMod q) + M*x = 0 then -1 else ((q:ℝ)-1)⁻¹

private theorem weightAP_moments (a M q : ℕ) (hq : q.Prime) (hM : ¬ q ∣ M) :
    letI : Fact q.Prime := ⟨hq⟩
    0 ≤ ((q:ℝ)-1)⁻¹ ∧ (∑ x, weightAP a M q x) = 0 ∧
      (∑ x, weightAP a M q x ^ 2) = q*((q:ℝ)-1)⁻¹ ∧ ∀ x, |weightAP a M q x| ≤ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (M : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hM
  let b : ZMod q := -(a : ZMod q) / M
  have he (x : ZMod q) : (a : ZMod q) + M*x = 0 ↔ x = b := by
    rw [show b = -(a : ZMod q) / M from rfl,eq_div_iff hn]
    constructor <;> intro h <;> linear_combination h
  have hpos : 1 ≤ (q:ℝ)-1 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  have hg : 0 ≤ ((q:ℝ)-1)⁻¹ := by positivity
  have hu (x : ZMod q) : weightAP a M q x = localKernel {b} ((q:ℝ)-1)⁻¹ x := by
    simp [weightAP, localKernel, he]
  have H := localKernel_moments ({b} : Finset (ZMod q)) (by simpa [ZMod.card] using hq.one_lt)
  simp only [card_singleton, ZMod.card, Nat.cast_one, one_div] at H
  simp_rw [hu]
  refine ⟨hg,H.1,H.2,fun x ↦ ?_⟩
  unfold localKernel
  split_ifs
  · norm_num
  · rw [abs_of_nonneg hg]
    exact inv_le_one_of_one_le₀ hpos

private theorem product_variance {d : ℕ} (hd : Squarefree d) :
    ∏ q ∈ d.primeFactors, ((q:ℝ)-1)⁻¹ = (d.totient:ℝ)⁻¹ := by
  rw [prod_inv_distrib]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
    Nat.div_self hd.ne_zero.bot_lt, one_mul, Nat.cast_prod]
  apply prod_congr rfl
  intro q hq
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le,Nat.cast_one]

/-- For t<Y the count of primes a+Mt is bounded by a harmonic main term and a
uniform polynomial error, including possible small prime values. -/
theorem progression_count_le (a M Y z : ℕ) (hM : 0 < M) (hz : 0 < z) :
    ((#((range Y).filter fun t ↦ (a+M*t).Prime) : ℕ) : ℝ) ≤
      Y/smallSieveDenominator M z + ((z:ℝ)+1)^4 + (z+1) := by
  classical
  let D := (Icc 1 z).filter (fun d ↦ Squarefree d ∧ d.Coprime M)
  let S := (range Y).filter fun t ↦ z < t ∧ (a+M*t).Prime
  let G := smallSieveDenominator M z
  let u (d n : ℕ) := ∏ q ∈ d.primeFactors, weightAP a M q n
  let g (d : ℕ) := (d.totient : ℝ)⁻¹
  have gsum : ∑ d ∈ D, g d = G := rfl
  have dprop {d} (hd : d ∈ D) := mem_filter.mp hd
  have hroot {d q} (hd : d ∈ D) (hq : q ∈ d.primeFactors) : ¬ q ∣ M := by
    intro h
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one
      ((Nat.coprime_iff_isRelPrime.mp (dprop hd).2.2 (Nat.dvd_of_mem_primeFactors hq) h).dvd)
  have hc (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      ∑ t ∈ range Y, u d t * u e t ≤ (if d=e then (Y:ℝ)*g d else 0) + (z:ℝ)^2 := by
    have H := squarefreeKernel_correlation (weightAP a M) (fun q ↦ ((q:ℝ)-1)⁻¹)
      (dprop hd).2.1 (dprop he).2.1 (fun q hq hprime ↦ by
        rcases mem_union.mp hq with h|h
        · exact weightAP_moments a M q hprime.out (hroot hd h)
        · exact weightAP_moments a M q hprime.out (hroot he h)) Y
    rw [product_variance (dprop hd).2.1] at H
    apply H.trans (add_le_add_right _ _)
    exact_mod_cast (show d*e ≤ z^2 by
      rw [sq]
      exact Nat.mul_le_mul (mem_Icc.mp (dprop hd).1).2 (mem_Icc.mp (dprop he).1).2)
  have hv (t) (ht : t ∈ S) (d) (hd : d ∈ D) : u d t = g d := by
    rw [show g d = _ from (product_variance (dprop hd).2.1).symm]
    apply prod_congr rfl
    intro q hq
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqt : q < t := (Nat.le_of_dvd (mem_Icc.mp (dprop hd).1).1
      (Nat.dvd_of_mem_primeFactors hq)).trans_lt ((mem_Icc.mp (dprop hd).1).2.trans_lt (mem_filter.mp ht).2.1)
    have hval : q < a+M*t := hqt.trans_le (by nlinarith [Nat.le_mul_of_pos_left t hM])
    have hnon : ¬ q ∣ a+M*t := fun h ↦ hval.ne ((Nat.prime_dvd_prime_iff_eq hqP (mem_filter.mp ht).2.2).mp h)
    unfold weightAP
    simp only [←Nat.cast_mul,←Nat.cast_add,ZMod.natCast_eq_zero_iff,ite_eq_right hnon]
  have H := square_sieve_bound D S Y u g ((z:ℝ)^2) (filter_subset _ _) hv hc
  rw [gsum] at H
  have hG : 1 ≤ G := by
    have hh : 1 ∈ D := by simpa [D] using (show 1 ≤ z by omega)
    have ht := single_le_sum (s := D) (f := g) (fun _ _ ↦ by dsimp [g]; positivity) hh
    simpa [gsum,g] using ht
  have hD : D.card ≤ z+1 := by
    exact (card_le_card (t := range (z+1)) (fun d hd ↦ mem_range.mpr (by have := (mem_Icc.mp (dprop hd).1).2; omega))).trans_eq (card_range _)
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg D.card)
    (show (D.card:ℝ) ≤ z+1 by exact_mod_cast hD) 2) (sq_nonneg (z:ℝ))
  have hs : (S.card:ℝ) ≤ Y/G + ((z:ℝ)+1)^4 := by
    apply (le_of_mul_le_mul_right _ (sq_pos_of_pos (by linarith : 0<G)))
    have hquad : (D.card:ℝ)^2 * (z:ℝ)^2 ≤ ((z:ℝ)+1)^4 := by
      apply hm.trans
      have hz0 : 0 ≤ (z:ℝ) := Nat.cast_nonneg _
      nlinarith only [hz0, sq_nonneg (z:ℝ), pow_nonneg hz0 3]
    have hscale := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ G^2 by nlinarith) (pow_nonneg (show 0 ≤ (z:ℝ)+1 by positivity) 4)
    have heq : (Y:ℝ)/G*G^2 = Y*G := by field_simp [show G ≠ 0 by linarith]
    nlinarith only [H,hquad,hscale,heq]
  have hcount : #((range Y).filter fun t ↦ (a+M*t).Prime) ≤ S.card+(z+1) := by
    apply (card_le_card (t := S ∪ range (z+1)) _).trans
      ((card_union_le ..).trans_eq (by rw [card_range]))
    intro t ht
    by_cases hb : t ≤ z
    · exact mem_union_right _ (mem_range.mpr (by omega))
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1,by omega,(mem_filter.mp ht).2⟩)
  have hh : ((#((range Y).filter fun t ↦ (a+M*t).Prime):ℕ):ℝ) ≤ S.card+(z+1) := by exact_mod_cast hcount
  exact hh.trans (add_le_add_left hs _)

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.progression_count_le

namespace RokickiConstant.LeastNonresidueSieve
open Finset Real

/-- A uniform sieve bound for a union of classes below X. The sixteenth root
sets the sieve level, independently of the modulus and selected classes. -/
theorem class_union_count_le {M X : ℕ} (hM : 0 < M) (hXM : M ≤ X) (hX : 1 < X)
    (A : Finset ℕ) :
    ((#((range X).filter fun p ↦ p.Prime ∧ p % M ∈ A) : ℕ) : ℝ) ≤
      A.card * (32*X/(M.totient*log X) + ((Nat.nthRoot 16 X : ℝ)+1)^4 +
        ((Nat.nthRoot 16 X : ℝ)+1)) := by
  classical
  let z := Nat.nthRoot 16 X
  let Y := X/M+1
  have hz : 0 < z := (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2 (by simpa using hX.le)
  have hg := log_le_smallSieveDenominator M z hM
  have hMx : 0 < (M:ℝ) := by exact_mod_cast hM
  have hxl : 0 < log X := log_pos (by exact_mod_cast hX)
  have hphi : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hlog : log X ≤ 16*log ((z:ℝ)+1) := by
    have H := Nat.lt_pow_nthRoot_add_one (by decide : 16 ≠ 0) X
    have H' : (X:ℝ) ≤ ((z:ℝ)+1)^16 := by exact_mod_cast H.le
    have ht := log_le_log (by positivity : 0<(X:ℝ)) H'
    simpa using ht
  have hY : (Y:ℝ) ≤ 2*X/M := by
    dsimp [Y]
    push_cast
    have H : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/M := Nat.cast_div_le
    have H' : 1 ≤ (X:ℝ)/M := (one_le_div hMx).2 (by exact_mod_cast hXM)
    rw [mul_div_assoc]
    linarith
  have hmain : (Y:ℝ)/smallSieveDenominator M z ≤ 32*X/(M.totient*log X) := by
    have hminor : (M.totient:ℝ)*log X/(16*M) ≤ smallSieveDenominator M z := by
      apply le_trans _ hg
      field_simp
      exact hlog
    have hG := lt_of_lt_of_le (show 0 < (M.totient:ℝ)*log X/(16*M) by positivity) hminor
    apply (div_le_iff₀ hG).2
    apply hY.trans
    calc
      _ = 32*X/(M.totient*log X)*((M.totient:ℝ)*log X/(16*M)) := by field_simp; ring
      _ ≤ _ := by gcongr
  let S := (range X).filter fun p ↦ p.Prime ∧ p % M ∈ A
  let T (a : ℕ) := (range Y).filter fun t ↦ (a+M*t).Prime
  have hsub : S ⊆ A.biUnion (fun a ↦ (T a).image (fun t ↦ a+M*t)) := by
    intro p hp
    obtain ⟨hpX,hP,ha⟩ := mem_filter.mp hp
    refine mem_biUnion.mpr ⟨p%M,ha,mem_image.mpr ⟨p/M,?_,Nat.mod_add_div p M⟩⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hpX).le)),?_⟩
    rwa [Nat.mod_add_div]
  have hcnt := (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum fun a _ ↦
    card_image_le (s := T a) (f := fun t ↦ a+M*t)))
  have hcnt' : (S.card:ℝ) ≤ ∑ a ∈ A, ((T a).card:ℝ) := by exact_mod_cast hcnt
  apply hcnt'.trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  exact (progression_count_le a M Y z hM hz).trans (by gcongr)

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.class_union_count_le
