/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedAreaTargets

/-! # Box cardinality and the exclusion of thin triangles -/

namespace RokickiConstant.MixedPower

private theorem row_count {k P : ℕ} (hk : 0 < k) (hp : k < P^7) :
    (k/P + 1)^7 ≤ 2^7*k^6 := by
  by_cases hz : k/P = 0
  · rw [hz,zero_add,one_pow]
    exact Nat.one_le_of_lt (by positivity)
  have h₁ : (k/P)^7 ≤ k^6 := by
    apply le_of_mul_le_mul_right _ hk
    calc
      _ ≤ (k/P)^7 * P^7 := Nat.mul_le_mul_left _ hp.le
      _ = (k/P * P)^7 := (mul_pow _ _ _).symm
      _ ≤ k^7 := Nat.pow_le_pow_left (Nat.div_mul_le_self k P) _
      _ = _ := pow_succ k 6
  calc
    _ ≤ (2*(k/P))^7 := Nat.pow_le_pow_left (by omega) _
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h₁

private theorem dist_of_modEq {a b P : ℕ} (h : a ≡ b [MOD P]) : P ∣ Nat.dist a b := by
  rcases le_total a b with h'|h'
  · rw [Nat.dist_eq_sub_of_le h']
    exact (Nat.modEq_iff_dvd' h').mp h
  · rw [Nat.dist_eq_sub_of_le_right h']
    exact (Nat.modEq_iff_dvd' h').mp h.symm

theorem mixedAreaLaw_proof : mixedAreaLaw := by
  rintro k hk F ⟨P,hP,_,ha,hc⟩
  constructor
  · calc
      _ ≤ ((k+1)*(k/P+1))^7 := Nat.pow_le_pow_left hc _
      _ = (k+1)^7*(k/P+1)^7 := mul_pow _ _ _
      _ ≤ (2*k)^7 * (2^7*k^6) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega) _) (row_count hk hP)
      _ = _ := by ring
  · refine ⟨P,hP,?_⟩
    intro u hu v hv w hw
    have hd : P ∣ doubleArea u v w := dist_of_modEq (ha u hu v hv w hw)
    refine ⟨hd,?_⟩
    rcases Nat.eq_zero_or_pos (doubleArea u v w) with h|h
    · exact Or.inl h
    exact Or.inr (hP.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd h hd) _))

theorem thinTriangleLaw_proof : thinTriangleLaw := by
  intro k hk F hf r hu hv hw
  obtain ⟨P,hP,ha⟩ := (mixedAreaLaw_proof k hk F hf).2
  have he : doubleArea (0,2*r+3) (r+1,r+1) (2*r+1,0) = 1 := by
    unfold doubleArea
    dsimp only
    rw [show 0*0+(r+1)*(2*r+3)+(2*r+1)*(r+1) =
      0*(r+1)+(r+1)*0+(2*r+1)*(2*r+3) + 1 by ring]
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hd := (ha _ hu _ hv _ hw).1
  rw [he] at hd
  rw [Nat.eq_one_of_dvd_one hd,one_pow] at hP
  omega

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedAreaLaw_proof
#print axioms RokickiConstant.MixedPower.thinTriangleLaw_proof
