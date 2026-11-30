/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseGridDenominators
import RokickiConstantPNT.Errors

/-! # The embedding-depth cone for smooth denominators -/

open Filter Finset Real Topology
namespace RokickiConstant.Stammer

private theorem eventually_digit_within {d : ℕ → ℕ} (hd : ∀ k, d k≤1) {μ ε : ℝ}
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (d k:ℝ))/n) atTop (𝓝 μ))
    (hμ : 0<μ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k:ℝ)<ε*n ∧ d (n+k)=1 := by
  have hlim := tendsto_binaryTail_rpow_inv hd hmean hμ
  have hε' : (1/2:ℝ)^ε < 1 := rpow_lt_one (by norm_num) (by norm_num) hε
  filter_upwards [hlim.eventually (lt_mem_nhds hε'),eventually_gt_atTop 0] with n hn hn0
  have hex := exists_eq_one_of_tendsto_sum_div hd hmean hμ n
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  have hz (i) (hi : i<k) : d (n+i)=0 := by
    have := Nat.find_min hex hi
    have := hd (n+i)
    omega
  have hv := binaryTail_le_one_div_two_pow hd hz
  have hlt := pow_lt_pow_left₀ hn (by positivity) (n := n) (by omega)
  rw [← rpow_mul_natCast (by norm_num),rpow_inv_natCast_pow (binaryTail_mem_Icc hd n).1 hn0.ne'] at hlt
  have hle : (1/2:ℝ)^(ε*n) < (1/2:ℝ)^(k:ℝ) := by
    rw [rpow_natCast,div_pow,one_pow]
    exact hlt.trans_le hv
  exact (rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num : (0:ℝ)<1/2) (by norm_num)).mp hle

/-- If 2q≤b, single digits suffice. Their positive densities exclude every quadratic-quality
denominator a fixed proportion above half the embedding depth. -/
theorem eventually_exclude_above_half_depth_of_density {B q : ℕ} (hq : 0<q) (hsize : 2*q≤B)
    {δ : ℝ} (hδ : 0<δ) : ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ}, 0<D → D ∣ q*B^n →
      (B:ℝ)^((1+δ)*(n:ℝ)) ≤ (D:ℝ)^2 → ∀ a : ℤ,
      1/(D:ℝ)^2 < |rokickiConstantBase B-(a:ℝ)/D| := by
  have hb : 2≤B := by omega
  have hb' : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have hc : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, ((1-rokickiDigit k:ℕ):ℝ))/n) atTop (𝓝 (1/2:ℝ)) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub PNT.tendsto_rokickiDigit_mean
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Nat.cast_sub (rokickiDigit_le_one _), Nat.cast_one,sum_sub_distrib,
      sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,div_self (by positivity : (n:ℝ)≠0)]
  have hε : 0 < δ/2 := by positivity
  have hfar := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hε
  filter_upwards [eventually_digit_within rokickiDigit_le_one PNT.tendsto_rokickiDigit_mean
    (by norm_num) hε,eventually_digit_within (fun i ↦ Nat.sub_le 1 (rokickiDigit i)) hc
    (by norm_num) hε,hfar.eventually_gt_atTop 2] with n hone hzero hn D hD hd hbig a
  obtain ⟨s,hs,hs'⟩ := hzero
  obtain ⟨t,ht,ht'⟩ := hone
  obtain ⟨z,he⟩ := scaled_grid_of_dvd hq (by omega) hD hd a
  have hz (i) (hi : i<1) : rokickiDigit (n+s+i)=0 := by
    have := rokickiDigit_le_one (n+s)
    have : i=0 := by omega
    simpa [this] using (show rokickiDigit (n+s)=0 by omega)
  have ho (i) (hi : i<1) : rokickiDigit (n+t+i)=1 := by simpa [show i=0 by omega] using ht'
  have hbound := base_grid_bound_of_two_runs hb hq (L:=1) (by simpa using hsize) one_pos hz ho z
  rw [← he] at hbound
  have hmax : (max s t : ℕ) < (δ/2)*(n:ℝ) := by exact_mod_cast (max_lt hs ht)
  have hdepth : ((n+max s t+1:ℕ):ℝ)+1 < (1+δ)*(n:ℝ) := by push_cast; push_cast at hmax; linarith
  by_contra! hbad
  have h := hbound.trans (mul_le_mul_of_nonneg_left hbad (sub_nonneg.mpr hb'.le))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : ((B:ℝ)-1)*(B:ℝ)^(n+max s t+1) ≤ (B:ℝ)^(((n+max s t+1:ℕ):ℝ)+1) := by
    rw [rpow_add_one (by linarith : (B:ℝ)≠0),rpow_natCast]
    nlinarith [pow_nonneg (Nat.cast_nonneg B : (0:ℝ)≤B) (n+max s t+1)]
  exact (rpow_lt_rpow_of_exponent_lt hb' hdepth).not_ge ((hbig.trans h).trans hh)

/-- Every sufficiently late pure base-six denominator dominated by the power of three
misses every quadratic-scale interval, using only the two positive digit densities. -/
theorem eventually_exclude_three_dominant :
    ∀ᶠ v : ℕ in atTop, ∀ u : ℕ, u ≤ v → ∀ a : ℤ,
      1/((2:ℝ)^u*3^v)^2 < |rokickiConstantBase 6-(a:ℝ)/((2:ℝ)^u*3^v)| := by
  let δ := log 9 / log 6 - 1
  have hl : 0 < log 6 := log_pos (by norm_num)
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hl).2 (by
    rw [one_mul]; exact log_lt_log (by norm_num) (by norm_num)))
  filter_upwards [eventually_exclude_above_half_depth_of_density (B:=6) (q:=1) one_pos (by decide) hδ] with v hv u huv a
  let D := 2^u*3^v
  have hd : D ∣ 1*6^v := by
    rw [one_mul,show (6:ℕ)=2*3 by decide,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 huv) (dvd_refl _)
  have hbig : (6:ℝ)^((1+δ)*(v:ℝ)) ≤ (D:ℝ)^2 := by
    have h₁ : (6:ℝ)^(1+δ) = 9 := by
      rw [rpow_def_of_pos (by norm_num)]
      dsimp [δ]
      have he : log 6*(1+(log 9/log 6-1))= log 9 := by field_simp; ring
      rw [he,exp_log (by norm_num : (0:ℝ)<9)]
    rw [rpow_mul (by norm_num),h₁,rpow_natCast,show (9:ℝ)=3^2 by norm_num,← pow_mul,
      Nat.mul_comm 2 v,pow_mul]
    dsimp [D]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))) 2
  simpa [D] using hv (D:=D) (by dsimp [D]; positivity) hd hbig a

/-- On the two-dominant side of base six, the valuation ratio of any quadratic-quality
denominator is eventually below every fixed positive slack above the critical slope. -/
theorem eventually_six_valuation_cone {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ u : ℕ in atTop, ∀ v : ℕ, v ≤ u → ∀ a : ℤ,
      |rokickiConstantBase 6-(a:ℝ)/((2:ℝ)^u*3^v)| ≤ 1/((2:ℝ)^u*3^v)^2 →
      (v:ℝ)/u < log (3/2)/(2*log 3)+ε := by
  have hl₆ : 0<log 6 := log_pos (by norm_num)
  have hl₃ : 0<log 3 := log_pos (by norm_num)
  let δ := ε*log 3/log 6
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [eventually_exclude_above_half_depth_of_density (B:=6) (q:=1) one_pos
    (by decide) hδ,eventually_gt_atTop 0] with u hu hu0 v hv a happrox
  have hu' : (0:ℝ)<u := by exact_mod_cast hu0
  by_contra! hratio
  have hc : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [log_div (by norm_num) (by norm_num)] at hratio
  have hmul := (le_div_iff₀ hu').mp hratio
  have hscaled := mul_le_mul_of_nonneg_right hmul (by positivity : 0≤2*log 3)
  have hrew : ((log 3-log 2)/(2*log 3)+ε)*(u:ℝ)*(2*log 3) =
      (log 3-log 2+2*ε*log 3)*u := by field_simp
  rw [hrew] at hscaled
  have hdel : δ*log 6=ε*log 3 := div_mul_cancel₀ _ hl₆.ne'
  have hexp : (1+δ)*(u:ℝ)*log 6 ≤ 2*((u:ℝ)*log 2+(v:ℝ)*log 3) := by
    nlinarith only [hscaled,congrArg (fun x : ℝ ↦ x*(u:ℝ)) hc,
      congrArg (fun x : ℝ ↦ x*(u:ℝ)) hdel,mul_nonneg (mul_nonneg hε.le hl₃.le) hu'.le]
  have hbig : (6:ℝ)^((1+δ)*(u:ℝ)) ≤ ((2:ℝ)^u*3^v)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by norm_num),log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
    exact hexp
  let D := 2^u*3^v
  have hd : D ∣ 1*6^u := by
    rw [one_mul,show (6:ℕ)=2*3 by decide,mul_pow]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 3 hv)
  have hh := hu (D:=D) (by dsimp [D]; positivity) hd (by simpa [D] using hbig) a
  exact (by simpa [D] using hh : 1/((2:ℝ)^u*3^v)^2 <
    |rokickiConstantBase 6-(a:ℝ)/((2:ℝ)^u*3^v)|).not_ge happrox

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.eventually_six_valuation_cone
