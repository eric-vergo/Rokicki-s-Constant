/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagDivisors
import research.PrimeLagAtom
import research.PrimeTripleMoment

/-! # Absorbing repeated lcm weights in a single-prime discrepancy bound -/

open Finset Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg GapCarry

private theorem loss_le_count (m : ℕ) : tripleLoss m ≤ divisorsCount m := by
  refine (sum_le_sum (s := m.divisors) (g := fun _ ↦ (1:ℝ)) fun d hd ↦ ?_).trans_eq ?_
  · exact div_le_self zero_le_one (Real.one_le_rpow
      (by exact_mod_cast Nat.pos_of_mem_divisors hd) (by norm_num))
  simp [divisorsCount]

theorem class_upper (Y Z m a : ℕ) (hm : 0 < m) :
    (#{p ∈ intervalPrimes Y Z | p ≡ a [MOD m]}:ℝ) ≤ Z / (m:ℝ) + 1 := by
  have hs : #{p ∈ intervalPrimes Y Z | p ≡ a [MOD m]} ≤ (range (Z/m+1)).card := by
    refine card_le_card_of_injOn (fun p ↦ p/m) ?_ ?_
    · intro p hp
      have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
    intro p hp q hq he
    have hv : p % m = q % m := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    change p/m=q/m at he
    exact (Nat.mod_add_div p m).symm.trans (by rw [hv,he,Nat.mod_add_div])
  rw [card_range] at hs
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left ((le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast Nat.div_mul_le_self Z m)) _

private noncomputable def cap (n m : ℕ) :=
  8 * (n:ℝ) * log n * (divisorsCount m:ℝ)^2 / m

theorem cutoff_small {n : ℕ} (hn : 0 < n) : cutoff n ≤ n := by
  unfold cutoff
  exact Nat.floor_le_of_le (by
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))

private theorem cap_error {n m : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hz : (oddPrime (2*n):ℝ) ≤ 6*n*log n) (hm : m ∈ squarefreeRange (cutoff n)) :
    primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (cap n m) := by
  intro a _
  obtain ⟨hm,hu,hs⟩ := sf_mem hm
  have hmn := hu.trans (cutoff_small hn)
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hφ := (atomBoundLaw_proof m hs).1.trans
    (pow_le_pow_left₀ (loss_nonneg _) (loss_le_count m) 2)
  have hτ : 1 ≤ (divisorsCount m:ℝ)^2 := one_le_pow₀
    ((one_le_tripleLoss hm).trans (loss_le_count m))
  have hL : (n:ℝ) ≤ n*log n := le_mul_of_one_le_right (Nat.cast_nonneg _) hl
  have hP : (n:ℝ)*log n ≤ n*log n*(divisorsCount m:ℝ)^2 :=
    le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hL) hτ
  rw [interval_count,abs_le]
  unfold cap
  constructor
  · have h : (n:ℝ) / m.totient ≤ 8*n*log n*(divisorsCount m:ℝ)^2/m := by
      rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg (α:=ℝ) n),
        mul_le_mul_of_nonneg_right hL (sq_nonneg (divisorsCount m:ℝ)),
        show 0 ≤ (n:ℝ)*log n*(divisorsCount m:ℝ)^2 from ((Nat.cast_nonneg _).trans hL).trans hP]
    linarith only [h, Nat.cast_nonneg (α:=ℝ)
      #{p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)) | p ≡ a [MOD m]}]
  · refine (sub_le_self _ (by positivity)).trans ((class_upper _ _ m a hm).trans ?_)
    rw [le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    linarith only [hz,hm',hL,hP,Nat.cast_nonneg (α:=ℝ) n]

private theorem weighted_sum {s : Finset ℕ} {E : ℕ → ℝ} (hp : ∀ m, 0 ≤ E m) :
    (∑ m ∈ s, (divisorsCount m:ℝ)^2 * E m)^2 ≤
      (∑ m ∈ s, E m) * ∑ m ∈ s, (divisorsCount m:ℝ)^4 * E m := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun m ↦ √(E m))
    (fun m ↦ (divisorsCount m:ℝ)^2 * √(E m))
  have h₁ (m) : √(E m) * ((divisorsCount m:ℝ)^2 * √(E m)) =
      (divisorsCount m:ℝ)^2 * E m := by
    rw [mul_left_comm,Real.mul_self_sqrt (hp m)]
  have h₂ (m) : ((divisorsCount m:ℝ)^2 * √(E m))^2 = (divisorsCount m:ℝ)^4 * E m := by
    rw [mul_pow,Real.sq_sqrt (hp m),← pow_mul]
  simp_rw [h₁,h₂,Real.sq_sqrt (hp _)] at h
  exact h

private theorem capped_sum {n : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    {E : ℕ → ℝ} (he : ∀ m, E m ≤ cap n m) :
    ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^4 * E m ≤
      8 * 2^64 * (log n)^65 * n := by
  have hp := zero_lt_one.trans_le hl
  refine le_trans (b := 8*n*log n * ∑ m ∈ Ioc 0 n, (divisorsCount m:ℝ)^6 / m) ?_ ?_
  · rw [mul_sum]
    refine le_trans (b := ∑ m ∈ squarefreeRange (cutoff n),
      8*n*log n * ((divisorsCount m:ℝ)^6 / m)) ?_ ?_
    · refine sum_le_sum fun m _ ↦ (mul_le_mul_of_nonneg_left (he m)
        (by positivity : 0 ≤ (divisorsCount m:ℝ)^4)).trans_eq ?_
      unfold cap
      ring
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro m hm
    obtain ⟨hm,hu,_⟩ := sf_mem hm
    exact mem_Ioc.mpr ⟨hm,hu.trans (cutoff_small hn)⟩
  refine (mul_le_mul_of_nonneg_left (divisorPowerLaw_proof 6 n)
    (by positivity : 0 ≤ 8*n*log n)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1 + log n ≤ 2*log n by linarith) 64)
    (by positivity : 0 ≤ 8*n*log n)).trans_eq ?_
  ring

private noncomputable def allowance (n : ℕ) (V : ℝ) :=
  √(V * (8 * 2^64 * (log n)^65 * n))

theorem errors_at {n : ℕ} {V : ℝ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hz : (oddPrime (2*n):ℝ) ≤ 6*n*log n)
    (hv : primeMeanError (cutoff n) 1 (oddPrime n) (oddPrime (2*n)) V) :
    ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
      (∀ m ∈ squarefreeRange (cutoff n), primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (E m)) ∧
      ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^2 * E m ≤ allowance n V := by
  obtain ⟨E,hE,he,hs⟩ := hv
  let G := fun m ↦ min (E m) (cap n m)
  have h₁ (m) : 0 ≤ G m := le_min (hE m) (by unfold cap; have := zero_lt_one.trans_le hl; positivity)
  have h₂ (m) (hm : m ∈ squarefreeRange (cutoff n)) : m ∈ testModuli (cutoff n) 1 :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(sf_mem hm).1,(sf_mem hm).2.1⟩,Nat.coprime_one_right _⟩
  refine ⟨G,h₁,fun m hm a ha ↦ le_min (he m (h₂ m hm) a ha)
    (cap_error hn hl hz hm a ha),?_⟩
  have hu : ∑ m ∈ squarefreeRange (cutoff n), G m ≤ V :=
    (sum_le_sum (fun m _ ↦ min_le_left (E m) (cap n m))).trans
      ((sum_le_sum_of_subset_of_nonneg (fun m hm ↦ h₂ _ hm) (fun m _ _ ↦ hE m)).trans hs)
  apply Real.le_sqrt_of_sq_le
  exact (weighted_sum h₁).trans (mul_le_mul hu
    (capped_sum hn hl (E:=G) fun _ ↦ min_le_right ..)
    (sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (h₁ m))
    ((sum_nonneg fun m _ ↦ h₁ m).trans hu))

theorem weightedError_of_progressions (hv : lagProgressions) : weightedErrorLaw := by
  obtain ⟨V,hv,hs⟩ := hv
  refine ⟨fun n ↦ allowance n (V n),?_,?_⟩
  · filter_upwards [hv,prime_at_triple,log_top.eventually_ge_atTop 1,eventually_gt_atTop 0]
      with n he hp hl hn
    have h : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hz : oddPrime (2*n) ≤ allPrime (3*n) := h.monotone (by omega : 2*n+1 ≤ 3*n)
    exact errors_at hn hl ((Nat.cast_le.mpr hz).trans hp) he
  intro k
  have ht := ((hs (2*k+65)).const_mul (8*2^64)).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hv,log_top.eventually_ge_atTop 1,eventually_gt_atTop 0] with n he hl hn
  obtain ⟨E,hE,_,hu⟩ := he
  have hV := (sum_nonneg fun m _ ↦ hE m).trans hu
  have hp := zero_lt_one.trans_le hl
  change √(8*2^64 * ((log n)^(2*k+65) * V n / n)) = (log n)^k * allowance n (V n) / n
  unfold allowance
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),pow_add,← pow_mul]
  field_simp
  ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.weightedError_of_progressions
