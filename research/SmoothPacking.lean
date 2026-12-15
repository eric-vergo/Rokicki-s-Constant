/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothBins

/-! # A determinant obstruction in a power interval -/

open Finset
namespace RokickiConstant.MixedPower

private theorem determinant_zero {a D c E : ℕ} (ha : primitivePair a D) (hc : primitivePair c E)
    (h : |(a:ℝ) * E - c * (D:ℝ)| < (a.gcd c:ℝ) * D.gcd E) : a = c ∧ D = E := by
  have he : a * E = c * D := by
    by_contra hn
    have hd : (a.gcd c : ℤ) * D.gcd E ∣ (a:ℤ)*E - c*(D:ℤ) := by
      apply dvd_sub
      · exact_mod_cast mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right D E)
      · exact_mod_cast mul_dvd_mul (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left D E)
    have hp : (a:ℤ)*E - c*(D:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    exact h.not_ge (by exact_mod_cast Int.le_of_dvd (abs_pos.mpr hp) ((dvd_abs _ _).mpr hd))
  have hac : a ∣ c := ha.2.2.dvd_of_dvd_mul_right (he ▸ dvd_mul_right a E)
  have hca : c ∣ a := hc.2.2.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right c D)
  have : a = c := Nat.dvd_antisymm hac hca
  exact ⟨this, mul_left_cancel₀ ha.1.ne' (this ▸ he.symm : a * D = a * E)⟩

private theorem half_error {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x B : ℝ} (hB : 1 < B)
    {M a D c E : ℕ} (ha : primitivePair a D) (hc : primitivePair c E)
    (hd : B^M ≤ (D:ℝ)) (he : (E:ℝ) < B^(M+1))
    (hr : smoothResidual S x a D ≤ 1 / (2*B^(S.card+1)))
    (hs : ∀ p ∈ S, signedLevel hB p a D = signedLevel hB p c E) :
    |D*x - a| * E < (a.gcd c:ℝ) * D.gcd E / 2 := by
  have hd₀ : 0 < (D:ℝ) := by exact_mod_cast ha.1.trans_le ha.2.1
  have hg : 0 < (a.gcd c:ℝ) * D.gcd E := by
    exact_mod_cast Nat.mul_pos (Nat.gcd_pos_of_pos_left c ha.1)
      (Nat.gcd_pos_of_pos_left E (ha.1.trans_le ha.2.1))
  have hpos : 0 < (smoothPart S a : ℝ) * smoothPart S D := by
    exact_mod_cast Nat.mul_pos (smoothPart_pos S a) (smoothPart_pos S D)
  have h := (div_le_div_iff₀ hpos (by positivity)).mp hr
  rw [one_mul, pow_succ] at h
  have ht := h.trans (common_smooth hB hS ha hc hs)
  have hb : |D*x - a| * D * B ≤ (a.gcd c:ℝ) * D.gcd E / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^S.card by positivity)
    linarith only [ht]
  rw [pow_succ] at he
  have hlt := he.trans_le (mul_le_mul_of_nonneg_right hd (by positivity))
  rcases (abs_nonneg (D*x - a)).eq_or_lt with hzero|hpos'
  · rw [← hzero, zero_mul]
    positivity
  · exact (mul_lt_mul_of_pos_left hlt hpos').trans_le (by rwa [← mul_assoc])

theorem smoothPackingLaw_proof : smoothPackingLaw := by
  classical
  intro S hS x B hB M F hF
  let code (w : ↥F) (p : ↥S) : Fin (2*M+1) :=
    ⟨(signedLevel hB p.1 w.1.1 w.1.2 + M).toNat, by
      obtain ⟨ha,_,hd,_⟩ := hF w.1 w.2
      have := signedLevel_bound hB p.1 ha hd
      omega⟩
  suffices Function.Injective code by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective code this
  intro v w he
  obtain ⟨ha,hD,hD',hr⟩ := hF v.1 v.2
  obtain ⟨hc,hE,hE',ht⟩ := hF w.1 w.2
  have hs : ∀ p ∈ S, signedLevel hB p v.1.1 v.1.2 = signedLevel hB p w.1.1 w.1.2 := by
    intro p hp
    have h₁ := signedLevel_bound hB p ha hD'
    have h₂ := signedLevel_bound hB p hc hE'
    have h₃ := congrArg Fin.val (congrFun he ⟨p,hp⟩)
    simp only [code] at h₃
    omega
  have h₁ := half_error hS hB ha hc hD hE' hr hs
  have h₂ := half_error hS hB hc ha hE hD' ht (fun p hp ↦ (hs p hp).symm)
  rw [Nat.gcd_comm w.1.1, Nat.gcd_comm w.1.2] at h₂
  apply Subtype.ext
  suffices h : |(v.1.1:ℝ) * w.1.2 - w.1.1 * (v.1.2:ℝ)| <
      (v.1.1.gcd w.1.1:ℝ) * v.1.2.gcd w.1.2 by
    exact Prod.ext (determinant_zero ha hc h).1 (determinant_zero ha hc h).2
  rw [show (v.1.1:ℝ) * w.1.2 - w.1.1 * (v.1.2:ℝ) =
    (w.1.2*x - w.1.1) * v.1.2 - (v.1.2*x - v.1.1) * w.1.2 by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) w.1.2),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.1.2)]
  linarith only [h₁,h₂]

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothPackingLaw_proof
