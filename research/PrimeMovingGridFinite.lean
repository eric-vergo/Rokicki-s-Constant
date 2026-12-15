/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMovingGridTargets

/-! # Two grid checks bound both binary valuations -/

open Real
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

private theorem rational_error {a : ℤ} {b D : ℕ} (hD : 0 < D)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2) :
    |(b:ℝ)*D*rokickiConstant - ((b*a:ℤ):ℝ)| ≤ (b:ℝ)/D := by
  have he : (b:ℝ)*D*rokickiConstant - ((b*a:ℤ):ℝ) = (b:ℝ)*D*(rokickiConstant-a/D) := by
    push_cast
    field_simp
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*D)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_
  field_simp

/-- A large binary factor in the scaled numerator would give an integer
at the earlier grid point, contradicting separation there. -/
private theorem no_factor {S J b D A : ℕ} {a : ℤ} (hs : 0 < S) (hJ : 10*S < J)
    (hD : 0 < D) (hb : (b:ℝ) ≤ D * (2:ℝ)^S) (he : |(b:ℝ)*D - A*2^J| ≤ 2^S)
    (hg : ∀ z : ℤ, 1/(2:ℝ)^S ≤ |A*(2:ℝ)^(J-4*S)*rokickiConstant-z|)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2) :
    ¬ (2:ℤ)^(4*S) ∣ (b:ℤ)*a := by
  rintro ⟨k,hk⟩
  have h₀ := (div_le_iff₀ (by positivity : (0:ℝ) < D)).mpr (by rwa [mul_comm] :
    (b:ℝ) ≤ 2^S * D)
  have h₁ := (rational_error (b := b) hD ha).trans h₀
  have h₂ : |((A:ℝ)*2^J-b*D)*rokickiConstant| ≤ 2^S := by
    rw [abs_mul,abs_of_nonneg rokickiConstant_mem_Icc.1,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) rokickiConstant_mem_Icc.2).trans he
  have hu := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hz : (b:ℝ)*D*rokickiConstant - ((b*a:ℤ):ℝ) + (A*2^J-b*D)*rokickiConstant =
      2^(4*S)*(A*(2:ℝ)^(J-4*S)*rokickiConstant-k) := by
    rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (by omega : 4*S ≤ J)]
    field_simp
    ring
  rw [hz,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(4*S))] at hu
  have hh := (mul_le_mul_of_nonneg_left (hg k) (by positivity)).trans hu
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hh
  have hl : (2:ℝ)^(2*S+1) < 2^(4*S) := pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ,two_mul,pow_add] at hl
  linarith only [hl,hh]

/-- With zero residual, all but fewer than 4S of the J binary factors
would belong to D. The later grid then rules out quadratic accuracy. -/
private theorem no_exact {S J b D A : ℕ} {a : ℤ} (hJ : 10*S < J) (hD : 0 < D)
    (hb : 0 < b) (hu : A ≤ 2^S) (hf : ¬ (2:ℤ)^(4*S) ∣ (b:ℤ)*a)
    (hg : ∀ z : ℤ, 1/(2:ℝ)^S ≤ |A*(2:ℝ)^J*rokickiConstant-z|)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2) : b*D ≠ A*2^J := by
  intro he
  have hv := rational_error (b := b) hD ha
  rw [← Nat.cast_mul,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp ((hg _).trans hv)
  rw [one_mul] at hh
  have hd : D ≤ b*2^S := by exact_mod_cast hh
  have hl : b.factorization 2 < 4*S := by
    by_contra! h
    have he' := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr h
    exact hf (dvd_mul_of_dvd_left (by exact_mod_cast he' : (2:ℤ)^(4*S) ∣ b) _)
  have hpow : 2^J ∣ b*D := by rw [he]; exact dvd_mul_left _ _
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_mul hb.ne' hD.ne',Finsupp.add_apply] at hpow
  have ht := Nat.le_of_dvd hD ((Nat.prime_two.pow_dvd_iff_le_factorization hD.ne').mpr
    (by omega : J-4*S ≤ D.factorization 2))
  have hlt : (2:ℕ)^((J-4*S)*2) ≤ 2^(S+J+S) := by
    rw [pow_mul,pow_add,pow_add]
    calc
      _ ≤ D*D := by rw [sq]; exact Nat.mul_le_mul ht ht
      _ ≤ b*2^S*D := Nat.mul_le_mul_right _ hd
      _ = b*D*2^S := by ring
      _ ≤ _ := by rw [he];gcongr
  exact (not_lt_of_ge hlt) (pow_lt_pow_right₀ (by decide) (by omega))

private theorem denominator_part {S J b D A : ℕ} (hJ : 10*S < J)
    (he : |(b:ℝ)*D - A*2^J| ≤ 2^S) (hne : b*D ≠ A*2^J) :
    D.factorization 2 ≤ S := by
  by_contra! h
  have hd : 2^(S+1) ∣ b*D := dvd_mul_of_dvd_right
    ((pow_dvd_pow 2 h).trans (Nat.ordProj_dvd D 2)) _
  have hj : 2^(S+1) ∣ A*2^J := dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hr := dvd_sub (Int.natCast_dvd_natCast.mpr hd) (Int.natCast_dvd_natCast.mpr hj)
  have hz : (↑(b*D:ℕ):ℤ) - ↑(A*2^J:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hr)
  have hu := (Nat.cast_le (α := ℝ)).mpr hl
  rw [← Int.cast_natCast (R := ℝ) (Int.natAbs _),Int.natCast_natAbs] at hu
  push_cast at hu
  exact (not_lt_of_ge (hu.trans he)) (pow_lt_pow_right₀ (by norm_num) (by omega))

private theorem height_lower {S J b D A : ℕ} (hJ : 10*S < J) (hA : 0 < A)
    (hb : (b:ℝ) ≤ D * (2:ℝ)^S) (he : |(b:ℝ)*D - A*2^J| ≤ 2^S) :
    (2:ℝ)^(J-1-S) ≤ (D:ℝ)^2 := by
  have hh : (2:ℝ)^S ≤ 2^(J-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hf : (2:ℝ)^J = 2^(J-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hl : (2:ℝ)^J ≤ A*2^J :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hA)
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^S by positivity)
  rw [← pow_add,Nat.sub_add_cancel (by omega)]
  linarith only [hh,hf,hl,(abs_le.mp he).1,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg D)]

theorem two_grids {S J b D A : ℕ} {a : ℤ} (hs : 0 < S) (hJ : 10*S < J)
    (hD : 0 < D) (hb : 0 < b) (hA : 0 < A) (hu : A ≤ 2^S)
    (hv : (b:ℝ) ≤ D * (2:ℝ)^S) (he : |(b:ℝ)*D - A*2^J| ≤ 2^S)
    (hg : ∀ n : ℕ, n ≤ J → J ≤ 2*n →
      ∀ z : ℤ, 1/(2:ℝ)^S ≤ |A*(2:ℝ)^n*rokickiConstant-z|)
    (ha : |rokickiConstant - a/(D:ℝ)| ≤ 1/(D:ℝ)^2) :
    b*D ≠ A*2^J ∧ a ≠ 0 ∧ (a.natAbs*D).factorization 2 < 5*S ∧
      (2:ℝ)^(J-1-S) ≤ (D:ℝ)^2 := by
  have hf := no_factor hs hJ hD hv he (hg _ (by omega) (by omega)) ha
  have hne := no_exact hJ hD hb hu hf (hg J le_rfl (by omega)) ha
  have hz : a ≠ 0 := by intro h; exact hf (by simp [h])
  refine ⟨hne,hz,?_,height_lower hJ hA hv he⟩
  have h₀ := Int.natAbs_ne_zero.mpr hz
  have hl : a.natAbs.factorization 2 < 4*S := by
    by_contra! h
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization h₀).mpr h
    exact hf (dvd_mul_of_dvd_right (by exact_mod_cast Int.natCast_dvd.mpr hh :
      (2:ℤ)^(4*S) ∣ a) _)
  rw [Nat.factorization_mul h₀ hD.ne',Finsupp.add_apply]
  have := denominator_part hJ he hne
  omega

end RokickiConstant.MarkedMoments.Lag.MovingGrid

#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.two_grids
