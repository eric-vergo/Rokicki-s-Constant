/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMovingGridTargets

/-! # Denominators outside the near-power multiple test -/

open Real
namespace RokickiConstant.MarkedMoments.Lag.MovingGrid

private theorem split_index {J k : ℕ} (hk : k < 3*J) :
    ∃ h r : ℕ, h ≤ 2 ∧ r < J ∧ k = J*h+r := by
  by_cases h : k < J
  · exact ⟨0,k,by decide,h,by simp⟩
  by_cases h' : k < 2*J
  · exact ⟨1,k-J,by decide,by omega,by omega⟩
  exact ⟨2,k-2*J,by decide,by omega,by omega⟩

/-- Modulo D, multiplication by 3 trades a whole block of J binary positions
for 1. The resulting small multiple of D cannot vanish, by reduction modulo 3. -/
theorem triple_residual {D J b k : ℕ} (hd : D+1 = 3*2^J) (hb : 0 < b) (hk : k < 3*J) :
    (D:ℝ) ≤ 18*|(b:ℝ)*D-2^k| := by
  obtain ⟨h,r,hh,hr,rfl⟩ := split_index hk
  have hD : 0 < D := by have : (0:ℕ) < 2^J := by positivity
                        omega
  let M := (3:ℤ)^h * ((b:ℤ)*D-2^(J*h+r)) + 2^r
  have hm : (D:ℤ) ∣ M := by
    have h₁ : 3*2^J ≡ 1 [MOD D] := by rw [← hd]; simp [Nat.ModEq]
    have h₂ := (h₁.pow h).mul_right (2^r)
    rw [mul_pow,one_pow,one_mul,← pow_mul,mul_assoc,← pow_add] at h₂
    have ht := Nat.modEq_iff_dvd.mp h₂
    push_cast at ht
    have he : M = (3:ℤ)^h*b*D + (2^r-3^h*2^(J*h+r)) := by unfold M;ring
    rw [he]
    exact dvd_add (dvd_mul_left ..) ht
  have hz : M ≠ 0 := by
    by_cases h₀ : h = 0
    · simp [M,h₀,ne_of_gt hb,ne_of_gt hD]
    intro hzero
    have hdiv : (3:ℤ) ∣ (2:ℤ)^r := by
      have ht : (3:ℤ) ∣ (3:ℤ)^h*((b:ℤ)*D-2^(J*h+r)) :=
        dvd_mul_of_dvd_left (dvd_pow_self _ h₀) _
      exact (dvd_add_right ht).mp (show (3:ℤ) ∣ M from hzero.symm ▸ dvd_zero _)
    have hu : (3:ℕ) ∣ 2^r := by exact_mod_cast hdiv
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hu)
  have hl : (D:ℝ) ≤ |(M:ℝ)| := by
    have hu := (Nat.cast_le (α := ℝ)).mpr
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hm))
    rwa [← Int.cast_natCast (R := ℝ) M.natAbs,Int.natCast_natAbs,Int.cast_abs] at hu
  unfold M at hl
  push_cast at hl
  have hv := hl.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^h),
    abs_of_pos (by positivity : (0:ℝ) < 2^r)] at hv
  have h₁ : (3:ℝ)^h ≤ 9 := by exact_mod_cast
    (show (3:ℕ)^h ≤ 3^2 from pow_le_pow_right₀ (by decide) hh)
  have h₂ : (2:ℝ)^r ≤ 2^J := pow_le_pow_right₀ (by norm_num) hr.le
  have h₃ : (D:ℝ)+1 = 3*2^J := by exact_mod_cast hd
  have h₄ : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  linarith only [hv,h₂,h₃,h₄,mul_le_mul_of_nonneg_right h₁ (abs_nonneg ((b:ℝ)*D-2^(J*h+r)))]

private theorem large_index {D J b k : ℕ} (hd : D+1 = 3*2^J) (hJ : 8 ≤ J)
    (hb : (b:ℝ) ≤ (D:ℝ)^((1:ℝ)+1/16)) (hk : 3*J ≤ k) :
    (2:ℝ)^((k:ℝ)/16) < |(b:ℝ)*D-2^k| := by
  have h₁ : (D:ℝ)+1 = 3*2^J := by exact_mod_cast hd
  have hu : (D:ℝ) ≤ 2^(J+2) := by
    rw [pow_add]
    linarith only [h₁,show (0:ℝ) < 2^J by positivity]
  have hj : (8:ℝ) ≤ J := by exact_mod_cast hJ
  have hl : 3*(J:ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 < (D:ℝ) := by linarith only [h₁,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := J)]
  have hp : (b:ℝ)*D ≤ (2:ℝ)^(k-1) := by
    refine (mul_le_mul_of_nonneg_right hb hD.le).trans ?_
    rw [← rpow_add_one hD.ne']
    refine (rpow_le_rpow hD.le hu (by norm_num : (0:ℝ) ≤ 1+1/16+1)).trans ?_
    rw [← rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)),← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    norm_num
    linarith only [hj,hl]
  have hq : (2:ℝ)^((k:ℝ)/16) < 2^(k-1) := by
    rw [← rpow_natCast]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith only [hj,hl]
  have h₂ : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  linarith only [hp,hq,h₂,neg_le_abs ((b:ℝ)*D-2^k)]

theorem triple_escape {D J : ℕ} (hd : D+1 = 3*2^J) (hJ : 8 ≤ J) :
    (∀ b k : ℕ, 0 < b → (b:ℝ) ≤ (D:ℝ)^((1:ℝ)+1/16) →
      (2:ℝ)^((k:ℝ)/16) < |(b:ℝ)*D-2^k|) ∧
    (∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD D] → 3*J ≤ P) := by
  have h₁ : (D:ℝ)+1 = 3*2^J := by exact_mod_cast hd
  have h₂ : (256:ℝ) ≤ 2^J := by
    exact_mod_cast (show 256 ≤ (2:ℕ)^J from pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hJ)
  constructor
  · intro b k hb hs
    rcases lt_or_ge k (3*J) with hk | hk
    · have hj : (8:ℝ) ≤ J := by exact_mod_cast hJ
      have hl : (k:ℝ) < 3*J := by exact_mod_cast hk
      have hp : (2:ℝ)^((k:ℝ)/16) ≤ 2^(J-5) := by
        rw [← rpow_natCast]
        apply rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_sub (by omega : 5 ≤ J)]
        norm_num
        linarith only [hj,hl]
      have h₃ : (2:ℝ)^J = 2^(J-5)*2^5 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      linarith only [triple_residual hd hb hk,h₁,h₂,h₃,hp]
    · exact large_index hd hJ hs hk
  · intro P hp hm
    by_contra! h
    have hu : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
    obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hu.le).mp hm.symm
    have hb₀ : 0 < b := by by_contra! h₀; rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at hb;omega
    have he : (b:ℝ)*D + 1 = 2^P := by
      exact_mod_cast (show b*D + 1 = 2^P by rw [mul_comm];omega)
    have hv := triple_residual hd hb₀ h
    rw [show (b:ℝ)*D-2^P = -1 by linarith only [he],abs_neg,abs_one] at hv
    linarith only [hv,h₁,h₂]

end RokickiConstant.MarkedMoments.Lag.MovingGrid

#print axioms RokickiConstant.MarkedMoments.Lag.MovingGrid.triple_escape
