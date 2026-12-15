/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMultipleHeight
import research.PrimeNearPowerProduct

/-! # Both valuations at an arbitrary near-power multiple -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.NearPower

/-- In the scaled approximation, dividing out a binary factor of a alone is
valid even when b and D have common factors. -/
private theorem numerator_loss {δ : ℝ} (hp : 0 < δ) (hq : δ ≤ 1/16) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, (R:ℝ) ≤ 2*δ*J → ∀ (b : ℕ) (a : ℤ),
      |rokickiConstant - ((b*a:ℤ):ℝ)/2^J| ≤ 4/2^(J-R) →
        a ≠ 0 ∧ (a.natAbs.factorization 2 : ℝ) < 3*δ*J := by
  obtain ⟨C,c,hC,hc,hs⟩ := dyadic_clearance
  have ht : Tendsto (fun n : ℕ ↦ exp (c*sqrt (log n))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (ht.eventually_gt_atTop (2*C/δ)))
  filter_upwards [eventually_ge_atTop (2*N),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (10/δ)] with J hJ hbig R hR b a ha
  have h₀ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg J)
  have hr : 2*R ≤ J := by exact_mod_cast (show 2*(R:ℝ) ≤ J by linarith only [h₀,hR])
  obtain ⟨hl,he⟩ := hN (J-R) (by omega)
  have hh : 2*C*exp (-c*sqrt (log ((J-R:ℕ):ℝ))) < δ := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hp).mp he]
  have hδ : 10 < δ*J := by linarith only [(div_lt_iff₀ hp).mp hbig]
  have hsmall (s : ℕ) (hd : (2:ℤ)^s ∣ a) : (s:ℝ) < 3*δ*J := by
    by_contra! hlarge
    have hrs : R ≤ s := by exact_mod_cast (show (R:ℝ) ≤ s by linarith only [hR,hlarge,hδ])
    let m := J-s
    obtain ⟨k,hk⟩ := dvd_mul_of_dvd_right
      ((pow_dvd_pow (2:ℤ) (by omega : J-m ≤ s)).trans hd) (b:ℤ)
    rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (by omega : m ≤ J)] at ha
    have hm := hl m (by omega) k (by
      rw [show (k:ℝ)/2^m = (2^J/2^m*k)/2^J by field_simp]
      exact ha)
    have ht' := mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (J-R))
    have ht'' : δ*((J-R:ℕ):ℝ) ≤ δ*J :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) hp.le
    have hb : (m:ℝ) + 3*δ*J ≤ J := by
      by_cases h : s ≤ J
      · unfold m
        rw [Nat.cast_sub h]
        linarith only [hlarge]
      · rw [show m = 0 by omega,Nat.cast_zero]
        linarith only [h₀,Nat.cast_nonneg (α := ℝ) J]
    have hh' : ((J-R:ℕ):ℝ) = J - (R:ℝ) := Nat.cast_sub (by omega)
    linarith only [hm,ht',ht'',hδ,hb,hR,hh']
  constructor
  · intro hz
    linarith only [hsmall J (by simp [hz]),h₀,Nat.cast_nonneg (α := ℝ) J]
  · exact hsmall _ (by exact_mod_cast (Int.natCast_dvd.mpr
      (Nat.ordProj_dvd a.natAbs 2 : (2:ℕ)^(a.natAbs.factorization 2) ∣ a.natAbs)))

/-- A dyadic D cannot occur here at quadratic precision, independently of b. -/
private theorem nonexact :
    ∀ᶠ J : ℕ in atTop, ∀ b D : ℕ, (2:ℝ)^(J-1) ≤ (D:ℝ)^3 →
      ∀ a : ℤ, |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2 → b*D ≠ 2^J := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (productLaw_proof 1 zero_lt_one)
  filter_upwards [eventually_ge_atTop (3*N+1)] with J hJ b D hl a ha he
  have hd : D ∣ 2^J := he ▸ dvd_mul_left D b
  obtain ⟨s,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at hl
  have hh := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hl
  have hn : near (2^s) s s := by
    refine ⟨by positivity,le_rfl,?_⟩
    simp
  exact (hN s (by omega) s _ hn (by simp) a ha).1 rfl

private theorem factor_bound {J R b D : ℕ} (hR : R < J)
    (hne : b*D ≠ 2^J) (he : |(b:ℝ)*D - 2^J| ≤ 2^R) : D.factorization 2 ≤ R := by
  let t := min J (D.factorization 2)
  have ht : (2:ℕ)^t ∣ D := (pow_dvd_pow _ (min_le_right ..)).trans (Nat.ordProj_dvd D 2)
  have hd := dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right ht b))
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 (min_le_left J (D.factorization 2))))
  have hp : (↑(b*D:ℕ):ℤ) - ↑(2^J:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hp) (Int.natCast_dvd.mp hd)
  have hu := (Nat.cast_le (α := ℝ)).mpr hl
  rw [← Int.cast_natCast (R := ℝ) (Int.natAbs _),Int.natCast_natAbs] at hu
  push_cast at hu
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hu.trans he)
  omega

theorem multiplierLaw_proof : multiplierLaw := by
  intro ε hε
  let δ := min (1/16:ℝ) (ε/32)
  have hp : 0 < δ := by unfold δ; positivity
  have hq : δ ≤ 1/16 := min_le_left _ _
  have hr : δ ≤ ε/32 := min_le_right _ _
  filter_upwards [numerator_loss hp hq,nonexact,eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/δ)]
    with J hsmall hn hJ he b D hb hD
  intro _ hsize hres a ha
  have hJ' : 2 ≤ δ*J := by linarith only [(div_le_iff₀ hp).mp he]
  obtain ⟨R,hR,hr',hl,h₁,h₂⟩ := multiple_height hp hq hJ' hb hD hsize hres
  have hne := hn b D hl a ha
  have ht : (D.factorization 2:ℝ) ≤ R := by exact_mod_cast factor_bound hr' hne h₁
  obtain ⟨ha₀,hs⟩ := hsmall R hR b a (multiple_close hD hr' h₁ h₂ ha)
  refine ⟨hne,ha₀,?_⟩
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha₀) hD.ne',Finsupp.add_apply]
  have hd : (D:ℝ)^ε = ((D:ℝ)^3)^(ε/3) := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (D:ℝ))]
    norm_num
    ring_nf
  rw [hd]
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ ε/3))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)),← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one]
  have hj : 2 ≤ (J:ℝ) := by exact_mod_cast hJ
  linarith only [ht,hs,hR,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right hj hε.le,hε]

end RokickiConstant.MarkedMoments.Lag.NearPower

#print axioms RokickiConstant.MarkedMoments.Lag.NearPower.multiplierLaw_proof
