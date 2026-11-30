/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.StammerDiscrepancy
import RokickiConstantPNT.CharacterSums
import ErdosProblems.Erdos696.SiegelWalfisz

/-! # Growing-period imbalance from the prime number theorem in progressions -/

open Filter Finset Real Erdos696
open scoped Topology

namespace RokickiConstant.Stammer

private theorem count_eq (n a : ℕ) (ha : a = 1 ∨ a = 3) :
    (piMod ((oddPrime n - 1 : ℕ) : ℝ) 4 a : ℝ) =
      ∑ k ∈ range n, if oddPrime k % 4 = a then (1 : ℝ) else 0 := by
  rw [piMod_natCast_eq]
  unfold BoundedGaps.Maynard.primeCountUpTo
  have hp := oddPrime_pos n
  rw [show oddPrime n - 1 + 1 = oddPrime n by omega]
  calc
    _ = ∑ _p ∈ (range (oddPrime n)).filter (fun p ↦ p.Prime ∧ p % 4 = a), (1 : ℝ) := by
      rcases ha with rfl | rfl <;> simp
    _ = _ := by
      rw [← filter_filter, sum_filter, PNT.sum_range_oddPrime]
      rcases ha with rfl | rfl <;> simp

private theorem excess_eq (n : ℕ) :
    excess 0 n = piMod ((oddPrime n - 1 : ℕ) : ℝ) 4 3 -
      (piMod ((oddPrime n - 1 : ℕ) : ℝ) 4 1 : ℝ) := by
  rw [count_eq n 3 (Or.inr rfl), count_eq n 1 (Or.inl rfl)]
  have h : (∑ k ∈ range n, if oddPrime k % 4 = 3 then (1 : ℝ) else 0) +
      (∑ k ∈ range n, if oddPrime k % 4 = 1 then (1 : ℝ) else 0) = n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range n, (1 : ℝ) := by
        apply sum_congr rfl
        intro k _
        rcases oddPrime_mod_four k with hk | hk <;> simp [hk]
      _ = _ := by simp
  let a : ℝ := ∑ k ∈ range n, if oddPrime k % 4 = 3 then (1 : ℝ) else 0
  let b : ℝ := ∑ k ∈ range n, if oddPrime k % 4 = 1 then (1 : ℝ) else 0
  change a + b = n at h
  have he : excess 0 n = 2 * a - n := by
    simp [excess, a, Real.rokickiDigit, oddPrime, apply_ite Nat.cast]
    norm_cast
  rw [he]
  change 2 * a - n = a - b
  linarith

private theorem prefix_bound : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ n, |excess 0 n| ≤ C * scale c n := by
  obtain ⟨C, c, hC, hc, _, hsw⟩ := exists_eventually_piMod_sw_nat 1 zero_lt_one
  let x (n : ℕ) := oddPrime n - 1
  have hx : Tendsto x atTop atTop := (tendsto_sub_atTop_nat 1).comp oddPrime_strictMono.tendsto_atTop
  have hl := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hx).eventually_ge_atTop 4
  have hbound : ∀ᶠ n : ℕ in atTop, |excess 0 n| ≤ (2*C) * scale c n := by
    filter_upwards [hx.eventually hsw, hl] with n hn hnlog
    have hq : (4 : ℝ) ≤ Real.log (x n) ^ (1 : ℝ) := by simpa using hnlog
    have h₁ := hn 4 (by decide) hq 1 (by decide)
    have h₃ := hn 4 (by decide) hq 3 (by decide)
    rw [excess_eq]
    change |(piMod (x n) 4 3 : ℝ) - piMod (x n) 4 1| ≤ 2*C * swError c (x n)
    rw [abs_le] at *
    constructor <;> linarith [h₁.1,h₁.2,h₃.1,h₃.2]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hs (n : ℕ) : 0 < scale c n := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le n)
    rw [oddPrime_zero] at h
    unfold scale
    have : 0 < oddPrime n - 1 := by omega
    positivity
  let M := ∑ i ∈ range N, |excess 0 i| / scale c i
  have hM : 0 ≤ M := sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hs i).le
  refine ⟨2*C+M, c, by positivity, hc, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (by nlinarith [mul_nonneg hM (hs n).le])
  · have hm : |excess 0 n| / scale c n ≤ M :=
      single_le_sum (fun i _ ↦ div_nonneg (abs_nonneg _) (hs i).le) (mem_range.mpr (by omega : n < N))
    have := (div_le_iff₀ (hs n)).mp hm
    nlinarith [mul_pos hC (hs n)]

/-- An unconditional two-endpoint discrepancy bound on the actual odd primes. -/
theorem repeatedExcessLaw_proof : repeatedExcessLaw := by
  obtain ⟨C,c,hC,hc,h⟩ := prefix_bound
  exact repeatedExcessLaw_of_prefix hC hc h

private theorem scale_index {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    scale c n ≤ (32 / (log 2 * c^2)) * swError (c/2) n := by
  let x := oddPrime n - 1
  have hnle : n ≤ x := by
    have h := Nat.add_two_le_nth_prime (n+1)
    change n ≤ Nat.nth Nat.Prime (n+1) - 1
    omega
  have hx2 : 2 ≤ x := by
    have h := oddPrime_strictMono.monotone (Nat.zero_le n)
    rw [oddPrime_zero] at h
    dsimp [x]
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hln : 0 < log x := log_pos hx
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hp := Chebyshev.pi_ge x
  have hcount : x.primeCounting = n + 1 := by
    rw [Nat.primeCounting_sub_one, oddPrime, Nat.primeCounting'_nth_eq]
  rw [hcount, Nat.cast_add, Nat.cast_one] at hp
  have hp' := (div_le_iff₀ hln).mp hp
  have hlog : log ((x : ℝ)+1) ≤ 2 * log x := by
    rw [two_mul, ← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxl : (x : ℝ) ≤ (4 / log 2) * n * log x := by
    apply (mul_le_mul_iff_of_pos_right h₂).mp
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hln.le]
  let t := c / 2 * sqrt (log x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpow := Real.pow_div_factorial_le_exp t ht 2
  norm_num at hpow
  have hsq := sq_sqrt hln.le
  have hle : log x ≤ 8 / c^2 * exp t := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hc)).mp
    field_simp
    dsimp [t] at hpow
    nlinarith [congrArg (fun z : ℝ ↦ c^2*z) hsq]
  have hs : sqrt (log n) ≤ sqrt (log x) :=
    sqrt_le_sqrt (log_le_log (by positivity) (by exact_mod_cast hnle))
  have hdec : exp (-t) ≤ exp (-(c/2) * sqrt (log n)) := by
    apply exp_monotone
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  change (x : ℝ) * exp (-c * sqrt (log x)) ≤ _
  calc
    _ ≤ ((4/log 2)*n*(8/c^2 * exp t)) * exp (-c * sqrt (log x)) := by
      gcongr
      exact hxl.trans (by gcongr)
    _ = (32/(log 2*c^2))*n*exp (-t) := by
      have he : exp t * exp (-c * sqrt (log x)) = exp (-t) := by
        rw [← exp_add]; congr 1; dsimp [t]; ring
      rw [← he]
      ring
    _ ≤ _ := by unfold swError; rw [← mul_assoc]; gcongr

/-- Uniform signed prime-digit discrepancy at every endpoint of a sufficiently long prefix. -/
theorem uniform_index_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ n ≤ N,
      |excess 0 n| ≤ C * swError c N := by
  obtain ⟨A,d,hA,hd,hp⟩ := prefix_bound
  have hlin (n : ℕ) : |excess 0 n| ≤ 1 * n := by
    have h₀ : 0 ≤ ∑ k ∈ range n, (Real.rokickiDigit k : ℝ) := by positivity
    have h₁ : ∑ k ∈ range n, (Real.rokickiDigit k : ℝ) ≤ n := by
      calc
        _ ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun i _ ↦ by exact_mod_cast Real.rokickiDigit_le_one i
        _ = _ := by simp
    rw [abs_le]; simp only [excess, zero_add]; constructor <;> linarith
  obtain ⟨C,c,hC,hc,_,he⟩ := exists_eventually_uniform_sw (f := excess 0)
    ⟨1,zero_lt_one,hlin⟩ ⟨A*(32/(log 2*d^2)),d/2,by positivity,by positivity,1,
      fun n hn ↦ (hp n).trans (by rw [mul_assoc]; gcongr; exact scale_index hd hn)⟩
  exact ⟨C,c,hC,hc,he⟩

/-- Every macroscopically repeated unbalanced prime word obeys the inverse period threshold. -/
theorem macroscopicPeriodLaw_proof : macroscopicPeriodLaw := by
  obtain ⟨C,c,hC,hc,hE⟩ := uniform_index_bound
  refine ⟨c/2, by positivity, fun δ hδ ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ exp ((c/2)*sqrt (log n))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity))
  filter_upwards [hE,ht.eventually_ge_atTop (2*C/δ),eventually_ge_atTop 1] with N hN hbig hN1
  intro U P R hu hδN hb hr
  let t := (c/2)*sqrt (log N)
  have htr : (2*C)/δ ≤ exp t := hbig
  have hsum := excess_add 0 U (R*P)
  rw [zero_add, excess_copies hr] at hsum
  have hdiff : (R : ℝ) ≤ 2*C*swError c N := by
    have hh := abs_sub (excess 0 (U+R*P)) (excess 0 U)
    rw [hsum,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg R)] at hh
    rw [← hsum] at hh
    nlinarith [hN _ (show U ≤ N by omega), hN _ hu, mul_le_mul_of_nonneg_left (one_le_abs_excess hb) (Nat.cast_nonneg R)]
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprod := hδN.trans (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg P))
  unfold swError at hprod
  have he : exp (-c * sqrt (log N)) * (exp t * exp t) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_zero]
    congr 1; dsimp [t]; ring
  have hz := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ exp t * exp t)
  have hfin : δ * (exp t * exp t) ≤ 2*C * P := by
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    calc
      _ = (δ*N)*(exp t*exp t) := by ring
      _ ≤ _ := hz
      _ = _ := by linear_combination (2*C*N*P)*he
  have hh := (div_le_iff₀ hδ).mp htr
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2*C)).mp
    ((mul_le_mul_of_nonneg_right hh (exp_pos t).le).trans (by linarith [hfin]))

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.repeatedExcessLaw_proof

#print axioms RokickiConstant.Stammer.macroscopicPeriodLaw_proof
