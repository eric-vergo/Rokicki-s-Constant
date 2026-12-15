/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassDiagonal
import research.external.PrimeClassWeightWidth
import research.external.PrimeClassWeightProjection
import research.external.PrimeClassCost
import research.PrimeClassVariance
import research.PrimeClassWeightEnergy

/-! # One nonzero class forces a logarithmic discrepancy cost -/

open Filter Finset Real
open scoped Classical
namespace RokickiConstant.PrimeClass

private theorem extend_weight {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℝ)
    (hw : ∀ u, |w u| ≤ 1) :
    ∃ v : ℕ → ℝ, Function.Periodic v q ∧ (∀ t, |v t| ≤ 1) ∧
      ∀ k, v (coprimePrime q k) = w (coprimePrimeUnit q k) := by
  let g (a : ZMod q) : ℝ := if h : IsUnit a then w h.unit else 0
  refine ⟨fun t ↦ g t, fun t ↦ by simp, fun t ↦ ?_, fun k ↦ ?_⟩
  · change |g t| ≤ 1
    unfold g
    split
    · exact hw _
    · norm_num
  · have h := (coprimePrimeUnit q k).isUnit
    change g (coprimePrimeUnit q k).val = _
    unfold g
    rw [dif_pos h,show h.unit = coprimePrimeUnit q k from Units.ext h.unit_spec]

theorem weightedCostLaw_proof (q : ℕ) [NeZero q] : weightedCostLaw q := by
  intro d hd A
  let D := 2*q*d^2
  have hD : 0 < D := by have := NeZero.pos q; unfold D; positivity
  filter_upwards [width_packet q D A hD,weightedProjectionLaw_proof q (2*(2*A+5)+2),
    height_upper q,lower_diagonal q,log_top.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n hp hproj hu hdg hl hn P hP w hw hwd f hf
  obtain ⟨H,R,S,hH,hN,h₁,hR,hb,hm,hs,h₂⟩ := hp
  obtain ⟨v,hv,hv₁,hv₂⟩ := extend_weight w hw
  have ht := varianceLaw_proof q R (coprimePrime q (2*n)) H (NeZero.pos q) S
    (fun ℓ hℓ ↦ by
      obtain ⟨h,hh,h',h''⟩ := hs ℓ hℓ
      have := Nat.le_mul_of_pos_left H (show 0 < 8*D by positivity)
      exact ⟨h,hh,by omega,h''⟩) v hv hv₁
  have hd' : (D:ℝ) = 2*q*d^2 := by unfold D; push_cast; rfl
  have hv₃ : (n:ℝ) ≤ D * ∑ k ∈ Ico n (2*n), v (coprimePrime q k)^2 := by
    simp only [hd',hv₂]
    exact hdg d w hwd
  have hmix := hproj D H hD S (fun ℓ hℓ ↦ by
    obtain ⟨h,hh,h',h''⟩ := hs ℓ hℓ
    exact ⟨h,hh,h',(Nat.cast_le.mpr h'').trans hR⟩) v hv hv₁ hv₃
  have hh := hN.trans ((height_lower q n).trans (Nat.sub_le _ 1))
  have hstrict := coprimePrime_strictMono (NeZero.ne q)
  have he := weightedEnergyLaw_proof _ _ n H hstrict hh P f hf
  have hpair := rankWindow_pair hstrict hh (w ∘ coprimePrimeUnit q) (test v S H)
  simp only [hv₂] at hmix
  simp only [Function.comp_apply] at hpair
  rw [← hpair] at hmix
  have hpos : 0 ≤ mass S := by unfold mass; positivity
  have hc := pow_le_pow_left₀ (by positivity) hmix 2
  rw [mul_pow] at hc
  have hh' := hc.trans (mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _))
  rw [← mul_assoc] at hh'
  rw [mul_assoc 4 (q:ℝ)] at ht
  rw [mul_assoc 16 (q:ℝ)] at hb
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg (D:ℝ))
  rw [show (D:ℝ)^2 * (32 * (coprimePrime q (2*n):ℝ) * P^2 + 4 * (H:ℝ)^2 *
      ∑ i ∈ Ico n (2*n), f i) =
      32 * (coprimePrime q (2*n):ℝ) * ((D:ℝ)*P)^2 + 4 * (H:ℝ)^2 *
      ((D:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i) by ring] at he'
  have hz := cost (by positivity) hl (by positivity) hu hm hb (h₂ P hP)
    (by positivity) he' ht hh'
  have hf₀ := sum_nonneg (s := Ico n (2*n)) (fun i _ ↦ (hf.1 i).1)
  refine hz.trans ?_
  rw [hd',show 2*A+6 = 2+(2*A+4) by omega,pow_add]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1200*(log n)^2))
    (by positivity)).trans_eq (by ring)

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.weightedCostLaw_proof
