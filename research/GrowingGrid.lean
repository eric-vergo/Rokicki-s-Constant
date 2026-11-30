/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GrowingGridTargets
import research.FixedGridLoss
import research.ConvergentError

/-! # A growing lower bound for odd factors of quadratic-quality approximations -/

open Filter Real Topology

namespace RokickiConstant.Stammer

/-- Opposite runs of length L starting early enough exclude every quadratic-quality
grid approximation whose grid multiplier is at most half of 2^L. -/
theorem two_mul_grid_gt_pow_of_quadratic {n s t L q : ℕ} (hq : 0 < q) (hL : 0 < L)
    (hstart : n + max s t + 1 < 2*n)
    (hz : ∀ j < L, rokickiDigit (n+s+j)=0) (ho : ∀ j < L, rokickiDigit (n+t+j)=1)
    (a : ℤ) (ha : |rokickiConstant - a / ((q:ℝ)*2^n)| ≤ 1 / ((q:ℝ)*2^n)^2) :
    2^L < 2*q := by
  by_contra! h
  have he := (grid_bound_of_two_runs hq h hL hz ho a).trans ha
  have hp : (2:ℝ)^(n+max s t+1) < 2^(2*n) := pow_lt_pow_right₀ (by norm_num) hstart
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hd : (2:ℝ)^n ≤ (q:ℝ)*2^n := le_mul_of_one_le_left (by positivity) hq'
  have hh : (2:ℝ)^(2*n) ≤ ((q:ℝ)*2^n)^2 := by
    rw [Nat.mul_comm 2 n,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd 2
  exact (one_div_lt_one_div_of_lt (by positivity) (hp.trans_le hh)).not_ge he

/-- At every sufficiently large binary depth, a quadratic-quality approximation needs
a grid multiplier larger than half a fixed positive power of the logarithm of that depth. -/
theorem grid_growth_of_uniform_runs (hr : growingRunWindowLaw) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |rokickiConstant - a / ((q:ℝ)*2^n)| ≤ 1 / ((q:ℝ)*2^n)^2 →
      (log n)^e < 2*q := by
  obtain ⟨c,hc,hr⟩ := hr
  refine ⟨c*log 2, mul_pos hc (log_pos (by norm_num)), ?_⟩
  filter_upwards [hr,eventually_ge_atTop 3] with n hn hn3 q hq a ha
  obtain ⟨L,hL,hw⟩ := hn
  obtain ⟨s,hs,hz⟩ := hw 0 (by decide)
  obtain ⟨t,ht,ho⟩ := hw 1 (by decide)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hlog : 1 < log n := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos _) (exp_one_lt_d9.trans_le (by linarith))
  have hL' : 0 < L := by
    have := (mul_pos hc (log_pos hlog)).trans_le hL
    exact_mod_cast this
  have hbound := two_mul_grid_gt_pow_of_quadratic hq hL' (by omega) hz ho a ha
  have hp : (log n)^(c*log 2) ≤ (2:ℝ)^L := by
    rw [rpow_def_of_pos (by linarith : 0 < log (n:ℝ)), ← rpow_natCast,
      rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply exp_monotone
    nlinarith [mul_le_mul_of_nonneg_right hL (log_nonneg (by norm_num : (1:ℝ)≤2))]
  exact hp.trans_lt (by exact_mod_cast hbound)

private theorem log_log_den_le {m : ℕ} (hm : 2 ≤ m) {D : ℕ} (hD : 1 ≤ D)
    (hDm : D ≤ m*2^m) : log (log D) ≤ 2 * log m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  by_cases h : D = 1
  · simp [h,log_nonneg (by linarith : (1:ℝ) ≤ m)]
  have hd : 1 < (D:ℝ) := by exact_mod_cast (show 1<D by omega)
  have hl := log_le_log (by linarith : (0:ℝ)<D)
    (show (D:ℝ) ≤ (m:ℝ)*2^m by exact_mod_cast hDm)
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu : log D ≤ (m:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
    nlinarith [log_le_sub_one_of_pos (by positivity : (0:ℝ)<m),
      mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg m)]
  simpa [log_pow] using log_le_log (log_pos hd) hu

private theorem power_absorb {e d : ℝ} (hd : 0 < d) (h₁ : d < e) (h₂ : d < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ 2 * log m →
      u^d ≤ (log m)^e / 2 ∧ u^d ≤ (m:ℝ)/2 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh (a : ℝ) (ha : 0 < a) := ((tendsto_rpow_atTop ha).comp hl).eventually_ge_atTop 4
  filter_upwards [hh _ (sub_pos.mpr h₁),hh _ (sub_pos.mpr h₂),
    eventually_ge_atTop 2] with m he hm hm2 u hu hub
  have hm' : (1:ℝ)<m := by exact_mod_cast (show 1 < m by omega)
  have hlog := log_pos hm'
  have H := (rpow_le_rpow hu hub hd.le).trans (show (2*log m)^d ≤ 2*(log m)^d by
    rw [mul_rpow (by norm_num) hlog.le]
    gcongr
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h₂.le)
  have h (a : ℝ) (ha : 4 ≤ (log m)^(a-d)) : u^d ≤ (log m)^a/2 := by
    have hb := mul_le_mul_of_nonneg_right ha (rpow_nonneg hlog.le d)
    rw [← rpow_add hlog,sub_add_cancel] at hb
    linarith
  exact ⟨h e he,(h 1 hm).trans (by rw [rpow_one]; linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ)<m)])⟩

/-- A uniform growing-run window gives a positive power of the double logarithm of
the full convergent denominator as an eventual lower bound for its odd part. -/
theorem polylogOddPartLaw_of_uniform_runs (hr : growingRunWindowLaw) (hesc : convergentOddPartEscape) :
    polylogOddPartLaw := by
  obtain ⟨e,he,hr⟩ := grid_growth_of_uniform_runs hr
  let d := min e 1 / 2
  have hp := lt_min he (by norm_num : (0:ℝ)<1)
  have hd : 0 < d := by dsimp [d]; positivity
  have h₁ : d < e := by dsimp [d]; linarith [min_le_left e 1]
  have h₂ : d < 1 := by dsimp [d]; linarith [min_le_right e (1:ℝ)]
  refine ⟨d,hd,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.and (power_absorb hd h₁ h₂))
  filter_upwards [hesc.eventually_ge_atTop (max N 3)] with i hi
  let r := rokickiConstant.convergent i
  let q := ordCompl[2] r.den
  let n := r.den.factorization 2
  change max N 3 ≤ q at hi
  change (log (log r.den))^d < (q:ℝ)
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hD : q*2^n = r.den := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  have hD' : (q:ℝ)*2^n = r.den := by exact_mod_cast hD
  have hd3 : 3 ≤ r.den := hD ▸ hq3.trans (Nat.le_mul_of_pos_right q (by positivity))
  have hu : 0 ≤ log (log r.den) := by
    apply log_nonneg
    rw [← log_exp 1]
    have hd' : (3:ℝ) ≤ r.den := by exact_mod_cast hd3
    exact log_le_log (exp_pos _) (exp_one_lt_d9.le.trans (by linarith))
  let m := max q n
  have hm : max N 3 ≤ m := hi.trans (le_max_left ..)
  have hDm : r.den ≤ m*2^m := hD ▸ Nat.mul_le_mul (le_max_left ..)
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have H := (hN m (by omega)).2 _ hu (log_log_den_le (by omega) r.pos hDm)
  by_cases h : q ≤ n
  · have hm' : m = n := max_eq_right h
    have he' := (hN n (by omega)).1 q hq r.num (by
      rw [hD', ← Rat.cast_def]
      exact ThirdGrid.abs_sub_convergent_le irrational_rokickiConstant' i)
    rw [hm'] at H
    linarith [H.1]
  · have hm' : m = q := max_eq_left (by omega)
    rw [hm'] at H
    have hq' : (0:ℝ)<q := by positivity
    linarith [H.2]

private theorem window_below_twice_index (hdef : dyadicPrimeDeficitLaw) :
    ∀ᶠ n : ℕ in atTop, (2*oddPrime n + ⌈log (oddPrime n)⌉₊).primeCounting < 2*n := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun x : ℕ ↦ 10*(log x)^3/x) atTop (𝓝 0) := by
    have hs := hsmall.const_mul 10
    rw [mul_zero] at hs
    refine hs.congr fun x ↦ ?_
    change 10 * (log (x:ℝ) ^ (3:ℝ) / (x:ℝ) ^ (1:ℝ)) = _
    rw [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast,rpow_one,mul_div_assoc]
  have hd : Tendsto _ _ _ := hdef
  have hcomp := (hd.sub h).eventually (lt_mem_nhds (by have := log_pos (by norm_num : (1:ℝ)<2); linarith : (0:ℝ) < 2*log 2-0))
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually hcomp,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp oddPrime_strictMono.tendsto_atTop)).eventually_ge_atTop 1]
    with n hn hlog
  let p := oddPrime n
  change 0 < (2*(p.primeCounting:ℝ)-(2*p).primeCounting)*log p^2/p-10*log p^3/p at hn
  have hp := oddPrime_pos n
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  change 1 ≤ log (p:ℝ) at hlog
  have hclear := (div_lt_div_iff_of_pos_right hp').mp (sub_pos.mp hn)
  have hev : 10*log p < 2*(p.primeCounting:ℝ)-(2*p).primeCounting := by
    apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos (by linarith : 0 < log (p:ℝ)))).mp
    linarith only [hclear]
  rw [primeCounting_oddPrime] at hev
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ log (p:ℝ) by linarith)
  have hbudget : (2*p).primeCounting + ⌈log p⌉₊ + 1 < 2*n := by
    exact_mod_cast (show ((2*p).primeCounting:ℝ)+⌈log p⌉₊+1 < 2*n by push_cast at hev; linarith)
  have hπ := Nat.primeCounting_add_le (a:=1) (by decide) (show 1 ≤ 2*p by omega) ⌈log p⌉₊
  simp at hπ
  exact hπ.trans_lt hbudget

/-- The prime-value window from Maynard (6.26) leaves enough room before index 2n
because the dyadic prime-count deficit dominates its logarithmic overhang. -/
theorem growingRunWindowLaw_of_prime_window (hr : uniformPrimeRunWindow) (hd : dyadicPrimeDeficitLaw) :
    growingRunWindowLaw := by
  obtain ⟨c,hc,hr⟩ := hr
  refine ⟨c,hc,?_⟩
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually hr,window_below_twice_index hd,
    eventually_ge_atTop 3] with n hn hcount hn3
  obtain ⟨L,hL,hw⟩ := hn
  have hnp : n ≤ oddPrime n := oddPrime_strictMono.id_le n
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hl : 1 < log (n:ℝ) := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos _) (exp_one_lt_d9.trans_le (by linarith))
  have hsmall := (mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0<log (n:ℝ))
    (log_le_log (by linarith : (0:ℝ)<n) (by exact_mod_cast hnp))) hc.le).trans hL
  have hpos : 0 < L := by exact_mod_cast (mul_pos hc (log_pos hl)).trans_le hsmall
  refine ⟨L,hsmall,fun b hb ↦ ?_⟩
  obtain ⟨s,hs,hs'⟩ := run_indices_of_prime_window hpos hb (hw b hb)
  exact ⟨s,hs.trans_lt hcount,hs'⟩

end RokickiConstant.Stammer
