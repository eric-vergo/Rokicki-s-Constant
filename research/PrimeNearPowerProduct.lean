/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeNearPowerTrailing

/-! # A small binary part of the whole product at quadratic accuracy -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

private theorem dyadic_loss {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ m ≤ L, ∀ k : ℤ, |rokickiConstant - k/(2:ℝ)^m| ≤ 4/2^L →
      (L:ℝ) - m < δ*L := by
  obtain ⟨C,c,hC,hc,hs⟩ := dyadic_clearance
  have ht : Tendsto (fun n : ℕ ↦ exp (c*sqrt (log n))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc)
  filter_upwards [hs,ht.eventually_gt_atTop (2*C/δ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (10/δ)]
    with L hl he hL m hm k hk
  refine (hl m hm k hk).trans_lt ?_
  have hh : 2*C*exp (-c*sqrt (log L)) < δ := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hδ).mp he]
  linarith only [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg L),(div_lt_iff₀ hδ).mp hL]

private theorem denominator_part {D J L : ℕ} (hn : near D J L) (hL : 0 < L)
    (hne : D ≠ 2^J) : D.factorization 2 ≤ J-L := by
  let t := min (D.factorization 2) J
  have hd : (2:ℕ)^t ∣ D := (pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd D 2)
  have hj : (2:ℕ)^t ∣ 2^J := pow_dvd_pow 2 (min_le_right _ _)
  have hv := dvd_sub (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr hj)
  have hz : (D:ℤ) - ↑(2^J:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hv)
  have he : (2:ℝ)^t ≤ |(D:ℝ) - 2^J| := by
    have he' := (Nat.cast_le (α := ℝ)).mpr hl
    rw [← Int.cast_natCast (R := ℝ) (Int.natAbs _),Int.natCast_natAbs] at he'
    push_cast at he'
    exact he'
  have ht := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (he.trans hn.2.2)
  have := hn.2.1
  omega

private theorem lower {J L D : ℕ} (hn : near D J L) (hL : 0 < L) : (2:ℝ)^(J-1) ≤ D := by
  have hJ := hn.2.1
  have hh := (abs_le.mp hn.2.2).1
  have hpow : (2:ℝ)^(J-L) ≤ 2^(J-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (2:ℝ)^J = 2^(J-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  linarith only [he,hh,hpow]

private theorem numerator_part {L J D : ℕ} {δ : ℝ} {a : ℤ}
    (hp : 0 < δ) (hq : δ ≤ 1/2) (hn : near D J L) (hL : 0 < L)
    (h : ∀ m ≤ L, ∀ k : ℤ, |rokickiConstant - k/(2:ℝ)^m| ≤ 4/2^L → (L:ℝ)-m < δ*L)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)) :
    a ≠ 0 ∧ (a.natAbs.factorization 2 : ℝ) < ((J-L:ℕ):ℝ) + δ*L := by
  have ht : 0 < (L:ℝ) := by positivity
  have hj := hn.2.1
  have small (s : ℕ) (hs : (2:ℤ)^s ∣ a) : (s:ℝ) < ((J-L:ℕ):ℝ) + δ*L := by
    by_cases h₀ : s ≤ J-L
    · exact lt_add_of_le_of_pos (by exact_mod_cast h₀) (by positivity)
    let m := J-s
    obtain ⟨b,hb⟩ := (pow_dvd_pow (2:ℤ) (by omega : J-m ≤ s)).trans hs
    have he := round_close hn (x := 0) (k := 0) (by norm_num) ha (by simp)
    rw [sub_zero,sub_zero,hb,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (by omega : m ≤ J)] at he
    have hh := h m (by omega) b (by
      rw [show (b:ℝ)/2^m = (2^J/2^m*b)/2^J by field_simp]
      exact he)
    have hm : 0 < (m:ℝ) := by linarith only [ht,hh,mul_le_mul_of_nonneg_right hq ht.le]
    have hm' : 0 < m := by exact_mod_cast hm
    have heq : (s:ℝ)+m = ((J-L:ℕ):ℝ)+L := by
      exact_mod_cast (show s+m = J-L+L by omega)
    linarith only [heq,hh]
  constructor
  · intro hz
    have hh := small J (by simp [hz])
    rw [Nat.cast_sub hj] at hh
    linarith only [ht,hh,mul_le_mul_of_nonneg_right hq ht.le]
  · exact small _ (by exact_mod_cast (Int.natCast_dvd.mpr
      (Nat.ordProj_dvd a.natAbs 2 : (2:ℕ)^(a.natAbs.factorization 2) ∣ a.natAbs)))

theorem productLaw_proof : productLaw := by
  intro ε hε
  let δ := min (1/2:ℝ) (ε/8)
  have hp : 0 < δ := by unfold δ; positivity
  have hq : δ ≤ 1/2 := min_le_left _ _
  have hr : δ ≤ ε/8 := min_le_right _ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (dyadic_loss hp)
  filter_upwards [eventually_ge_atTop (2*N+2)] with J hJ L D hn hd a ha
  have hj := hn.2.1
  have hJ' : 2 ≤ (J:ℝ) := by exact_mod_cast (show 2 ≤ J by omega)
  have hl : (J:ℝ) ≤ 2*L := by
    rw [Nat.cast_sub hj] at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg J)]
  have hl' : J ≤ 2*L := by exact_mod_cast hl
  have hL : 0 < L := by omega
  have hne : D ≠ 2^J := by
    intro he
    rw [he,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm J 2] at ha
    have hb := hN (2*J) (by omega) J (by omega) a (ha.trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    push_cast at hb
    linarith only [hJ',hb,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg J)]
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr hn.1
  have ha' := ha.trans (one_div_le_one_div_of_le hD
    (le_self_pow₀ (by exact_mod_cast hn.1 : 1 ≤ (D:ℝ)) (by decide)))
  obtain ⟨ha₀,hs⟩ := numerator_part hp hq hn hL (hN L (by omega)) ha'
  have ht : (D.factorization 2:ℝ) ≤ ((J-L:ℕ):ℝ) := by exact_mod_cast denominator_part hn hL hne
  refine ⟨hne,ha₀,?_⟩
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha₀) hn.1.ne',Finsupp.add_apply]
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow (by positivity) (lower hn hL) hε.le)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)),← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one]
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hp.le
  have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg J)
  have h₃ := mul_le_mul_of_nonneg_right hJ' hε.le
  linarith only [hs,ht,hd,h₁,h₂,h₃,hε]

theorem sequenceLaw_proof : sequenceLaw := by
  intro ε hε J L D hJ hL
  have hs := productLaw_proof ε hε
  have hδ : (0:ℝ) < min (1/2) (ε/8) := by positivity
  filter_upwards [hJ.eventually hs,hJ.eventually (eventually_gt_atTop 0),
    hL.eventually (gt_mem_nhds hδ)] with i hi hj hl hn a ha
  exact (hi _ _ hn ((div_lt_iff₀ (by positivity : (0:ℝ) < J i)).mp hl).le a ha).2.2

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.productLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.sequenceLaw_proof
