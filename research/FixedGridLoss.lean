/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FixedGridLossTargets
import research.ShortPeriodRate
import research.DyadicPrimeRuns

/-! # Lower bounds on simultaneous approximations on fixed grids -/

open Filter Topology Real Finset
namespace RokickiConstant.Stammer

private theorem ordered_grid_bound {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) {n u v L q : ℕ}
    (hq : 0 < q) (hL : 2*q ≤ 2^L) (huv : u ≤ v)
    (hz : ∀ i < L, d (n+u+i) = 0) (ho : d (n+v) = 1) (a : ℤ) :
    1 / (2 : ℝ)^(n+v+1) ≤ |(∑' k, (d k : ℝ)/2^(k+1)) - a/((q:ℝ)*2^n)| := by
  classical
  have he : ∃ j, d (n+u+j) = 1 := ⟨v-u,by rwa [show n+u+(v-u)=n+v by omega]⟩
  let j := Nat.find he
  have hj : d (n+u+j) = 1 := Nat.find_spec he
  have hjv : j ≤ v-u := Nat.find_min' he (by rwa [show n+u+(v-u)=n+v by omega])
  have hjL : L ≤ j := by by_contra! h; have := hz j h; omega
  let s := u+(j-L)
  have hs : n+s+L = n+u+j := by dsimp [s]; omega
  have hzero (i) (hi : i < L) : d (n+s+i) = 0 := by
    have hm := Nat.find_min he (show j-L+i < j by omega)
    have hi' : n+s+i = n+u+(j-L+i) := by dsimp [s]; omega
    rw [hi']
    have := hd (n+u+(j-L+i))
    omega
  exact (one_div_pow_le_one_div_pow_of_le (by norm_num : (1:ℝ)≤2)
    (by omega : n+s+L+1 ≤ n+v+1)).trans (grid_bound_of_word hd hq hL hzero (hs ▸ hj) a)

/-- Opposite monochromatic words separate all grid numerators, whichever word occurs first. -/
theorem grid_bound_of_two_runs {n s t L q : ℕ} (hq : 0 < q) (hL : 2*q ≤ 2^L)
    (hpos : 0 < L) (hz : ∀ i < L, rokickiDigit (n+s+i) = 0)
    (ho : ∀ i < L, rokickiDigit (n+t+i) = 1) (a : ℤ) :
    1 / (2:ℝ)^(n+max s t+1) ≤ |rokickiConstant - a/((q:ℝ)*2^n)| := by
  rcases le_total s t with h | h
  · rw [max_eq_right h]
    exact ordered_grid_bound rokickiDigit_le_one hq hL h hz (by simpa using ho 0 hpos) a
  rw [max_eq_left h]
  let d := fun i ↦ 1-rokickiDigit i
  have hd (i) : d i ≤ 1 := Nat.sub_le _ _
  have hh := ordered_grid_bound (n := n) hd hq hL h (fun i hi ↦ by simp [d,ho i hi])
    (by simp [d,show rokickiDigit (n+s)=0 by simpa using hz 0 hpos]) ((q : ℤ)*2^n-a)
  have hsum := binaryTail_add_binaryTail_one_sub rokickiDigit_le_one 0
  change binaryTail rokickiDigit 0 + binaryTail d 0 = 1 at hsum
  simp only [binaryTail,Nat.zero_add] at hsum
  change rokickiConstant + (∑' k, (d k:ℝ)/2^(k+1)) = 1 at hsum
  have hdiff : (∑' k, (d k:ℝ)/2^(k+1)) - (((q : ℤ)*2^n-a : ℤ):ℝ)/((q:ℝ)*2^n) =
      -(rokickiConstant - a/((q:ℝ)*2^n)) := by
    push_cast
    field_simp
    linear_combination ((q:ℝ)*2^n)*hsum
  rwa [hdiff,abs_neg] at hh

/-- Convert consecutive primes in a value window into digits at the corresponding indices. -/
theorem run_indices_of_prime_window {n L b Y : ℕ} (hL : 0<L) (hb : b≤1)
    (hr : ∃ r : ℕ, ∀ j < L, let p := Nat.nth Nat.Prime (r+j)
      oddPrime n ≤ p ∧ p ≤ Y ∧ p ≡ (if b=0 then 1 else 3) [MOD 4]) :
    ∃ s, n+s+1 ≤ (Y).primeCounting ∧ ∀ j < L, rokickiDigit (n+s+j)=b := by
  obtain ⟨r,hr⟩ := hr
  have hh := hr 0 hL
  cases r with
  | zero =>
    have h := oddPrime_strictMono.monotone (Nat.zero_le n)
    rw [oddPrime_zero] at h
    have := hh.1
    simp [Nat.nth_prime_zero_eq_two] at this
    omega
  | succ k =>
    have hh₁ : oddPrime n ≤ oddPrime k := by simpa [oddPrime] using hh.1
    have hh₂ : oddPrime k ≤ Y := by simpa [oddPrime] using hh.2.1
    have hk := oddPrime_strictMono.le_iff_le.mp hh₁
    have hπ := Nat.monotone_primeCounting hh₂
    rw [primeCounting_oddPrime] at hπ
    refine ⟨k-n,by omega,fun j hj ↦ ?_⟩
    have hmod := (hr j hj).2.2
    rw [show n+(k-n)+j=k+j by omega]
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    · apply rokickiDigit_eq_zero_iff.mpr
      simpa [Nat.succ_add,Nat.ModEq] using hmod
    · apply rokickiDigit_eq_one_iff.mpr
      simpa [Nat.succ_add,Nat.ModEq] using hmod

/-- The analytic input is used only to locate the two opposite runs. -/
theorem eventually_grid_bound_primeCounting (hr : dyadicPrimeRunLaw) {q L : ℕ}
    (hq : 0<q) (hL : 2*q ≤ 2^L) (hp : 0<L) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, 1 / (2:ℝ)^((2*oddPrime n).primeCounting) ≤
      |rokickiConstant - a/((q:ℝ)*2^n)| := by
  obtain ⟨C,h⟩ := hr L hp
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually (h 4 (by decide) 1 (by decide)),
    oddPrime_strictMono.tendsto_atTop.eventually (h 4 (by decide) 3 (by decide))] with n hz ho a
  obtain ⟨rz,hz⟩ := hz
  obtain ⟨ro,ho⟩ := ho
  obtain ⟨s,hs,hs₀⟩ := run_indices_of_prime_window hp (by decide : 0≤1) ⟨rz,fun j hj ↦
    ⟨(hz j hj).1,(hz j hj).2.1,(hz j hj).2.2.2⟩⟩
  obtain ⟨t,ht,ht₁⟩ := run_indices_of_prime_window hp (by decide : 1≤1) ⟨ro,fun j hj ↦
    ⟨(ho j hj).1,(ho j hj).2.1,(ho j hj).2.2.2⟩⟩
  exact (one_div_pow_le_one_div_pow_of_le (by norm_num : (1:ℝ)≤2) (by omega :
    n+max s t+1 ≤ (2*oddPrime n).primeCounting)).trans (grid_bound_of_two_runs hq hL hp hs₀ ht₁ a)

private theorem count_ratio :
    Tendsto (fun n : ℕ ↦ ((2*oddPrime n).primeCounting:ℝ) / n) atTop (𝓝 2) := by
  let p := oddPrime
  let A := fun x : ℕ ↦ (PNT.classCount 1 0 x : ℝ) * log x / x
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa [A] using PNT.tendsto_classCount_mul_log_div (q:=1) (a:=0) (by decide) (by decide) (by decide)
  have hp : Tendsto p atTop atTop := oddPrime_strictMono.tendsto_atTop
  have hp₂ : Tendsto (fun n ↦ 2*p n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change p n ≤ 2*p n; omega) hp
  have h₁ := (hA.comp hp₂).div (hA.comp hp) one_ne_zero
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hc := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := log 2)).div_atTop hlog))
    (by norm_num : (1:ℝ)+0 ≠ 0)
  have h := (((h₁.const_mul 2).mul hl).mul hc)
  norm_num only [div_one,one_mul,one_div,add_zero,mul_one,inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp₀ : (0:ℝ)<p n := by exact_mod_cast oddPrime_pos n
  have hl₀ : log (p n) ≠ 0 := (log_pos (by exact_mod_cast (prime_oddPrime n).one_lt)).ne'
  have hcl (x : ℕ) : PNT.classCount 1 0 x = x.primeCounting' := by
    simp [PNT.classCount,Nat.primeCounting',Nat.count_eq_card_filter_range,Nat.mod_one]
  have hcp : (p n).primeCounting' = n+1 := Nat.primeCounting'_nth_eq _
  have hcp₂ : (2*p n).primeCounting = (2*p n).primeCounting' := by
    rw [Nat.primeCounting_eq_primeCounting'_succ,Nat.primeCounting',Nat.count_succ]
    have hnp : ¬ (2*p n).Prime := Nat.not_prime_mul (by decide) (prime_oddPrime n).ne_one
    simp [hnp]
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hlogp : 0 < log (p n) := log_pos (by exact_mod_cast (prime_oddPrime n).one_lt)
  have hl' : log 2 + log (p n) ≠ 0 := by positivity
  simp only [Pi.div_apply,Function.comp_apply,A,hcl,hcp,← hcp₂,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one,log_mul (by norm_num : (2:ℝ)≠0) hp₀.ne']
  change _ = ((2*p n).primeCounting : ℝ)/n
  field_simp
  ring

private theorem nearest_le_one {q n : ℕ} (hq : 0<q) :
    |rokickiConstant-round (q*2^n*rokickiConstant)/((q:ℝ)*2^n)| ≤ 1 := by
  let D : ℝ := q*2^n
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (one_le_pow₀ (by norm_num))
  have hpos : 0 < D := by linarith
  change |rokickiConstant - round (D*rokickiConstant)/D| ≤ 1
  have he : rokickiConstant - round (D*rokickiConstant)/D =
      (D*rokickiConstant-round (D*rokickiConstant))/D := by field_simp
  rw [he,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  linarith [abs_sub_round (D*rokickiConstant)]

/-- The two dyadic-window runs give a lower Nth-root limit of at least one quarter. -/
theorem quarterGridLaw_of_runs (hr : dyadicPrimeRunLaw) : quarterGridLaw := by
  intro q hq
  let v := fun n : ℕ ↦ |rokickiConstant-round (q*2^n*rokickiConstant)/((q:ℝ)*2^n)|^((n:ℝ)⁻¹)
  have hlower := eventually_grid_bound_primeCounting hr hq (show 2*q < 2^(2*q) from Nat.lt_two_pow_self).le
    (by omega : 0<2*q)
  have ht := (tendsto_const_nhds (x := (1/2:ℝ))).rpow count_ratio (Or.inl (by norm_num))
  have hu : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_of_eventually_le (a:=1)
    (Eventually.of_forall fun n ↦ Real.rpow_le_one (abs_nonneg _) (nearest_le_one hq) (by positivity))
  have hv : IsBoundedUnder (· ≥ ·) atTop v := isBoundedUnder_of_eventually_ge (a:=0)
    (Eventually.of_forall fun n ↦ Real.rpow_nonneg (abs_nonneg _) _)
  apply (le_liminf_iff hu.isCoboundedUnder_ge hv).2
  intro z hz
  have hz' : z < (1/2:ℝ)^(2:ℝ) := by norm_num at *; linarith
  filter_upwards [ht.eventually (lt_mem_nhds hz'),hlower] with n hn he
  apply hn.trans_le
  change (1/2:ℝ)^(((2*oddPrime n).primeCounting:ℝ)/n) ≤ _
  rw [div_eq_mul_inv ((2*oddPrime n).primeCounting:ℝ) n, Real.rpow_mul (by norm_num),Real.rpow_natCast,div_pow,one_pow]
  exact Real.rpow_le_rpow (by positivity) (he _) (by positivity)

/-- The exponent 2+ε can occur at only finitely many depths on a fixed grid. -/
theorem eventually_grid_error_gt_two (hr : dyadicPrimeRunLaw) {q : ℕ} (hq : 0<q)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, ((q:ℝ)*2^n)^(-(2+ε)) <
      |rokickiConstant - a/((q:ℝ)*2^n)| := by
  have hratio := count_ratio.eventually (gt_mem_nhds (by linarith : (2:ℝ)<2+ε))
  have he := eventually_grid_bound_primeCounting hr hq (show 2*q < 2^(2*q) from Nat.lt_two_pow_self).le
    (by omega : 0<2*q)
  filter_upwards [hratio,he,eventually_gt_atTop 0] with n hn hh hn₀ a
  have hnr : (0:ℝ)<n := by exact_mod_cast hn₀
  have hlt := (div_lt_iff₀ hnr).mp hn
  have hd : (2:ℝ)^n ≤ (q:ℝ)*2^n := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
  calc
    _ ≤ ((2:ℝ)^n)^(-(2+ε)) := Real.rpow_le_rpow_of_nonpos (by positivity) hd (by linarith)
    _ = ((2:ℝ)^((2+ε)*n))⁻¹ := by
      rw [Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm]
    _ < 1/(2:ℝ)^((2*oddPrime n).primeCounting) := by
      rw [one_div, inv_lt_inv₀ (by positivity) (by positivity),← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    _ ≤ _ := hh a

/-- All exceptional numerator-depth pairs form a finite set, including unreduced ones. -/
theorem finite_fixed_grid_superquadratic (hr : dyadicPrimeRunLaw) {q : ℕ} (hq : 0<q)
    {ε : ℝ} (hε : 0<ε) :
    {z : ℕ × ℤ | |rokickiConstant - z.2/((q:ℝ)*2^z.1)| <
      ((q:ℝ)*2^z.1)^(-(2+ε))}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_grid_error_gt_two hr hq hε)
  let B : ℤ := ⌈(|rokickiConstant|+1)*((q:ℝ)*2^N)⌉
  apply ((Set.finite_Iio N).prod (Set.finite_Icc (-B) B)).subset
  rintro ⟨n,a⟩ ha
  change |rokickiConstant - (a:ℝ)/((q:ℝ)*2^n)| < ((q:ℝ)*2^n)^(-(2+ε)) at ha
  obtain hn : n<N := by
    by_contra! hn
    exact (hN n hn a).not_gt ha
  have hD : (1:ℝ) ≤ (q:ℝ)*2^n := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq)
    (one_le_pow₀ (by norm_num))
  have hpos : (0:ℝ)<(q:ℝ)*2^n := by linarith
  have hsmall := ha.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith))
  have h₂ : |(a:ℝ)/((q:ℝ)*2^n)| ≤ |rokickiConstant|+1 := by
    have ht := abs_sub_le ((a:ℝ)/((q:ℝ)*2^n)) rokickiConstant 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    linarith
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at h₂
  have hpow : (2:ℝ)^n ≤ 2^N := pow_le_pow_right₀ (by norm_num) hn.le
  have hB : (|rokickiConstant|+1)*((q:ℝ)*2^n) ≤ (|rokickiConstant|+1)*((q:ℝ)*2^N) := by gcongr
  have hb : |(a:ℝ)| ≤ (B:ℝ) := (h₂.trans hB).trans (Int.le_ceil _)
  have hab : |a| ≤ B := by exact_mod_cast hb
  exact ⟨hn,abs_le.mp hab⟩

/-- Opposite runs of the prescribed length start within the indicated power of the index. -/
theorem eventually_two_runs_of_clusterSizeAt {L : ℕ} (hL : 0<L) {θ β : ℝ}
    (hθ : 0≤θ) (hlt : θ<β) (ha : ThirdGrid.ClusterSizeAt L θ) :
    ∀ᶠ n : ℕ in atTop, ∃ s t : ℕ, ((n+max s t+1 : ℕ):ℝ) ≤ n+(n:ℝ)^β ∧
      (∀ i<L, rokickiDigit (n+s+i)=0) ∧ ∀ i<L, rokickiDigit (n+t+i)=1 := by
  let γ := (θ+β)/2
  have hg : θ<γ := by dsimp [γ]; linarith
  have hgb : γ<β := by dsimp [γ]; linarith
  obtain ⟨W,C,hzero⟩ := ThirdGrid.boundedRun_of_clusterSizeAt hθ hL (by decide : 0≤1) ha
  obtain ⟨V,D,hone⟩ := ThirdGrid.boundedRun_of_clusterSizeAt hθ hL (by decide : 1≤1) ha
  let K : ℕ := 2*(W+V)+C+D+1
  have hK := ((tendsto_rpow_atTop (sub_pos.mpr hgb)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K:ℝ)
  filter_upwards [hzero,hone,ThirdGrid.eventually_prime_pow_le_index (hθ.trans_lt hg) hg,
    hK,eventually_ge_atTop 1] with n hz ho hh hk hn
  obtain ⟨s,hs,hs₀⟩ := hz
  obtain ⟨t,ht,ht₁⟩ := ho
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hg1 : 1 ≤ (n:ℝ)^γ := one_le_rpow (by exact_mod_cast hn) (hθ.trans hg.le)
  have hceil : (⌈(oddPrime n : ℝ)^θ⌉₊:ℝ) ≤ 2*(n:ℝ)^γ :=
    (Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg _) _)).le.trans (by linarith)
  have hmax : max s t + 1 ≤ W*⌈(oddPrime n:ℝ)^θ⌉₊+C+(V*⌈(oddPrime n:ℝ)^θ⌉₊+D)+1 := by omega
  have h₁ : (max s t + 1 : ℕ) ≤ (K:ℝ)*(n:ℝ)^γ := by
    apply (Nat.cast_le.mpr hmax : ((max s t+1:ℕ):ℝ) ≤ _).trans
    dsimp [K]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg W),
      mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg V),
      mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg C),
      mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg D)]
  have h₂ : (K:ℝ)*(n:ℝ)^γ ≤ (n:ℝ)^β := by
    calc
      _ ≤ (n:ℝ)^(β-γ)*(n:ℝ)^γ := mul_le_mul_of_nonneg_right hk (rpow_nonneg hn'.le _)
      _ = _ := by rw [← rpow_add hn',sub_add_cancel]
  have h₃ : ((n+max s t+1 : ℕ):ℝ) ≤ n+(n:ℝ)^β := by
    have := h₁.trans h₂
    push_cast at *
    linarith
  exact ⟨s,t,h₃,hs₀,ht₁⟩

/-- One fixed cluster size L with 2q≤2ᴸ gives a simultaneous subexponential loss bound. -/
theorem gridPowerLoss_of_clusterSizeAt {L q : ℕ} (hL : 0<L) (hq : 0<q)
    (hsize : 2*q ≤ 2^L) {θ β : ℝ} (hθ : 0≤θ) (hlt : θ<β)
    (ha : ThirdGrid.ClusterSizeAt L θ) : gridPowerLoss q β := by
  filter_upwards [eventually_two_runs_of_clusterSizeAt hL hθ hlt ha] with n hn a
  obtain ⟨s,t,h₃,hs₀,ht₁⟩ := hn
  apply le_trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num) h₃)
  rw [Real.rpow_natCast,div_pow,one_pow]
  exact grid_bound_of_two_runs hq hsize hL hs₀ ht₁ a

/-- Maynard's fixed-tuple window hypothesis at the single requisite size gives the power
7/12+ε for the actual grid error, without a restriction on the parity of the repetend. -/
theorem gridPowerLoss_seven_twelfths {L q : ℕ} (hL : 0<L) (hq : 0<q) (hsize : 2*q≤2^L)
    (ha : ∀ η : ℝ, 0<η → η<5/12 → ThirdGrid.ClusterSizeAt L (7/12+η))
    {ε : ℝ} (hε : 0<ε) : gridPowerLoss q (7/12+ε) := by
  let η := min (ε/2) (1/12)
  have hp : 0<η := lt_min (by positivity) (by norm_num)
  have he : η<ε := (min_le_left _ _).trans_lt (by linarith)
  apply gridPowerLoss_of_clusterSizeAt hL hq hsize (by linarith : 0 ≤ 7/12+η) (by linarith)
  exact ha η hp ((min_le_right _ _).trans_lt (by norm_num))

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.gridPowerLoss_seven_twelfths
