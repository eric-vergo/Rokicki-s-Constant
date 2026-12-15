/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitWeakCharacter
import research.DigitPairLimit
import research.DigitBoundary

/-! # Exact angular probability criterion for the prime series -/

open Filter Topology Real
open scoped ComplexConjugate
namespace RokickiConstant
namespace Angular

private noncomputable def scaled (d : ℕ) (r : ℝ) : ℂ :=
  ((1-r^2 : ℝ) : ℂ) * energyMode r d

private theorem scaled_iff (d : ℕ) (L : ℝ) (hL : 0 ≤ L) (hL' : L ≤ 1) :
    lagProductMean d L ↔ Tendsto (scaled d) (𝓝[<] 1) (𝓝 (L:ℂ)) := by
  rw [radialPairLaw_proof d L hL hL']
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, (((1-r^2)*(energyMode r d).re : ℝ) : ℂ) = scaled d r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r hr' hr
    rw [scaled,digitFourierLaw_proof d r (show 0 < r from hr).le hr',
      Complex.ofReal_re,Complex.ofReal_mul]
  constructor
  · exact fun h ↦ h.ofReal.congr' he
  · intro h
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (h.congr' (he.mono fun _ h ↦ h.symm))

private theorem zero_scaled : Tendsto (scaled 0) (𝓝[<] 1) (𝓝 (1/2)) := by
  have h : lagProductMean 0 (1/2) := by
    have he (i : ℕ) : lagDigit 0 i = (rokickiDigit i : ℝ) := by
      have hbit : rokickiDigit i = 0 ∨ rokickiDigit i = 1 := by
        have := rokickiDigit_le_one i
        omega
      rcases hbit with hh|hh <;> simp [lagDigit,hh]
    simpa only [lagProductMean,halfDigitMean,he] using halfDigitMean_proof
  simpa using (scaled_iff 0 (1/2) (by norm_num) (by norm_num)).mp h

private theorem scaled_ratio (d : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, atRadius r (fourier (-(d:ℤ))) = scaled d r / scaled 0 r := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with r hr' hr
  have hp : ((1-r^2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr (pow_lt_one₀ (show 0 < r from hr).le
      (show r < 1 from hr') (by decide : (2:ℕ) ≠ 0))).ne'
  rw [normalized_character,scaled,scaled,mul_div_mul_left _ _ hp]

theorem character_iff (d : ℕ) :
    Tendsto (fun r ↦ atRadius r (fourier (-(d:ℤ)))) (𝓝[<] 1) (𝓝 (1/2)) ↔
      lagProductMean d (1/4) := by
  rw [scaled_iff _ _ (by norm_num) (by norm_num)]
  constructor
  · intro h
    have ht := h.mul zero_scaled
    rw [show (1/2:ℂ)*(1/2) = ((1/4:ℝ):ℂ) by norm_num] at ht
    apply ht.congr'
    filter_upwards [scaled_ratio d,zero_scaled.eventually_ne (by norm_num : (1/2:ℂ) ≠ 0)]
      with r hr hne
    exact (congrArg (· * scaled 0 r) hr).trans (div_mul_cancel₀ _ hne)
  · intro h
    have ht := h.div zero_scaled (by norm_num)
    rw [show ((1/4:ℝ):ℂ) / (1/2) = 1/2 by norm_num] at ht
    exact ht.congr' ((scaled_ratio d).mono fun _ h ↦ h.symm)

end Angular
open Angular

theorem angularWeakLaw_proof : angularWeakLaw := by
  constructor
  · intro h d hd
    have ht : Tendsto (fun r ↦ atRadius r (fourier (-(d:ℤ)))) (𝓝[<] 1)
        (𝓝 (candidate (fourier (-(d:ℤ))))) := h _
    rw [candidate_character,ite_eq_right (by omega : (d:ℤ) ≠ 0)] at ht
    exact (character_iff d).mp ht
  · intro h
    apply weak_of_characters
    intro n
    rcases lt_trichotomy n 0 with hn|hn|hn
    · obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      rw [show n = -(d:ℤ) by omega,candidate_character,ite_eq_right (by omega : (d:ℤ) ≠ 0)]
      exact (character_iff d).mpr (h d (by omega))
    · subst n
      have he : candidate (fourier 0) = 1 := by simpa using candidate_character 0
      rw [he]
      apply tendsto_const_nhds.congr'
      filter_upwards [scaled_ratio 0,zero_scaled.eventually_ne (by norm_num : (1/2:ℂ) ≠ 0)]
        with r hr hne
      simpa [div_self hne] using hr.symm
    · obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le hn.le
      have ht := ((character_iff d).mpr (h d (by omega))).star
      rw [show n = -(-n) by ring,candidate_character,ite_eq_right (by omega : -n ≠ 0)]
      rw [hd]
      simpa only [negative_character,starRingEnd_apply,star_star,star_div₀,star_one,
        star_ofNat] using ht

end RokickiConstant

#print axioms RokickiConstant.angularWeakLaw_proof
