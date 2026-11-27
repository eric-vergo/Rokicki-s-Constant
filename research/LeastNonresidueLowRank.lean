/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueProgression
import research.SpectrumTransferMultiplicity

/-! # Uniform small-rank bounds for the genuine least nonresidue -/

open Finset Real
namespace RokickiConstant.LeastNonresidueSieve
open PNT PNT.ModulusTargets

/-- Odd prime moduli below X for which the least nonsquare is the Nth odd prime. -/
noncomputable def rankPopulation (X N : ℕ) :=
  (range X).filter fun p ↦ p.Prime ∧ 2 < p ∧ leastNonresidue p = oddPrime N

/-- The canonical modulus needed to test through the preceding odd prime has
logarithm at most ten times the next prime. -/
theorem log_predictionModulus_le (N : ℕ) : log (predictionModulus N) ≤ 10*(oddPrime N:ℝ) := by
  have he : ∑ i ∈ range N, log (oddPrime i) ≤ Chebyshev.theta (oddPrime N) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_image (f := fun q : ℕ ↦ log q)
      (g := oddPrime) (s := range N) (fun _ _ _ _ h ↦ oddPrime_strictMono.injective h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact Nat.mem_primesLE.mpr ⟨oddPrime_strictMono.monotone (mem_range.mp hi).le,prime_oddPrime _⟩
    · intro q hq _
      exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le)
  have hc := (Chebyshev.theta_le_psi (oddPrime N)).trans
    (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _))
  have hbase : (3:ℝ) ≤ oddPrime N := by exact_mod_cast (oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le N))
  rw [predictionModulus,Nat.cast_mul, Nat.cast_prod,log_mul (by norm_num)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast (oddPrime_pos i).ne'),
    log_prod fun i _ ↦ by exact_mod_cast (oddPrime_pos i).ne']
  norm_num
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (oddPrime N): (0:ℝ)≤_)]

/-- The main term has a geometric rank factor, with a uniform additive remainder.
The bound applies whenever the observed least-nonresidue value is at most log(X)/160. -/
theorem rankPopulation_card_le {N X : ℕ} (hX : 1<X) (hs : 160*(oddPrime N : ℝ) ≤ log X) :
    ((rankPopulation X N).card : ℝ) ≤
      32 * X / (2^(N+1) * log X) + 3*((Nat.nthRoot 16 X:ℝ)+1)^5 := by
  classical
  let M := predictionModulus N
  let z := Nat.nthRoot 16 X
  let A := unresolvedClasses N
  have hM : 0 < M := predictionModulus_pos _
  have hlx : 0 < log X := log_pos (by exact_mod_cast hX)
  have hMz : M ≤ z := by
    apply (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2
    have he := log_predictionModulus_le N
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← log_le_log_iff (by positivity) (by positivity),Nat.cast_pow,log_pow]
    change ((16:ℕ):ℝ) * log (predictionModulus N) ≤ _
    norm_num
    linarith
  have hzX : z ≤ X := (Nat.le_self_pow (by decide : 16 ≠ 0) z).trans
    (Nat.pow_nthRoot_le (.inl (by decide)))
  have hP : (2:ℝ)^(N+1)*A.card = M.totient := by
    exact_mod_cast (show 2^(N+1)*A.card=M.totient by
      rw [pow_succ, mul_right_comm, show 2^N*A.card = _ from two_pow_mul_card_unresolvedClasses N,
        mul_comm, two_mul_card_eligibleClasses])
  let B := (range X).filter fun p ↦ p.Prime ∧ p % M ∈ A
  have hB := class_union_count_le hM (hMz.trans hzX) hX A
  have hcnt : (rankPopulation X N).card ≤ B.card + (M+1) := by
    apply (card_le_card (t := B ∪ range (M+1)) _).trans ((card_union_le ..).trans_eq (by rw [card_range]))
    intro p hp
    obtain ⟨hx,hprime,ho,hval⟩ := mem_filter.mp hp
    by_cases h : p ∣ M
    · exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hM h)))
    let : Fact p.Prime := ⟨hprime⟩
    have hu := ((leastNonresidue_eq_nth_iff (p := p) (by omega) (N+1)).mp hval).1
    have hclass := (isUnresolvedClass_mod_iff hprime h).2 (fun i hi ↦ hu i (by omega))
    obtain ⟨hlt,hcop,hall⟩ := hclass
    refine mem_union_left _ (mem_filter.mpr ⟨hx,hprime,?_⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hcop,hall 0 (Nat.zero_le _)⟩,
      fun k hk ↦ hall (k+1) (by omega)⟩
  have hA : A.card ≤ M := (card_le_card (t := range M) fun c hc ↦
    (mem_filter.mp (mem_filter.mp hc).1).1).trans_eq (card_range M)
  have hz : 0 ≤ (z:ℝ) := Nat.cast_nonneg _
  have hφ : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hmain : (A.card:ℝ)*(32*X/(M.totient*log X)) = 32*X/(2^(N+1)*log X) := by
    rw [← hP]
    have ha : (A.card:ℝ) ≠ 0 := by intro h; rw [h,mul_zero] at hP; linarith
    field_simp
  have hrem : (A.card:ℝ)*(((z:ℝ)+1)^4+(z+1))+(M+1) ≤ 3*((z:ℝ)+1)^5 := by
    have hh : (A.card:ℝ) ≤ z+1 := by exact_mod_cast (show A.card ≤ z+1 by omega)
    have hm : (M:ℝ)+1 ≤ z+1 := by exact_mod_cast (Nat.add_le_add_right hMz 1)
    have h1 : 1 ≤ (z:ℝ)+1 := by linarith
    calc
      _ ≤ (z+1)*(((z:ℝ)+1)^4+(z+1))+(z+1) := by gcongr
      _ ≤ _ := by
        have h2 := pow_le_pow_right₀ h1 (by decide : 2≤5)
        have h3 := pow_le_pow_right₀ h1 (by decide : 1≤5)
        nlinarith only [h2,h3]
  have hc' : ((rankPopulation X N).card:ℝ) ≤ B.card+(M+1) := by exact_mod_cast hcnt
  change (B.card:ℝ) ≤ A.card*(_+((z:ℝ)+1)^4+(z+1)) at hB
  nlinarith only [hc',hB,hmain,hrem]

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.rankPopulation_card_le
