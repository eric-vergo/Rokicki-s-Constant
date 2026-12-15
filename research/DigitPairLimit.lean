/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitCesaro
import research.DigitPairLimitTargets
import research.DigitFourier

/-! # Equivalence of radial mode limits and arithmetic pair means -/

open Filter Topology Finset Real
namespace RokickiConstant

private theorem centered_limit {α : Type*} {l : Filter α} {f g : α → ℝ} {L : ℝ}
    (he : ∀ᶠ x in l, f x - L = g x) : Tendsto f l (𝓝 L) ↔ Tendsto g l (𝓝 0) := by
  constructor
  · intro h
    exact ((show Tendsto (fun x ↦ f x - L) l (𝓝 0) by simpa using h.sub_const L)).congr' he
  · intro h
    have hh : Tendsto (fun x ↦ g x + L) l (𝓝 L) := by simpa using h.add_const L
    exact hh.congr' (he.mono fun x hx ↦ by simp [← hx])

private theorem lag_abel (d : ℕ) (L : ℝ) (hL : 0 ≤ L) (hL' : L ≤ 1) :
    lagProductMean d L ↔
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, lagDigit d i * s^i) (𝓝[<] 1) (𝓝 L) := by
  have ha (i : ℕ) : |lagDigit d i - L| ≤ 1 := by
    obtain ⟨hl,hu⟩ := lagDigit_bounds d i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply Iff.trans _ (Iff.trans (Tauber.bounded_iff ha) _)
  · apply centered_limit
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hp : (0:ℝ) < n := by positivity
    field_simp
  · symm
    apply centered_limit
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with s hs' hs
    change 0 < s at hs
    change s < 1 at hs'
    have hg := hasSum_geometric_of_lt_one hs.le hs'
    simp_rw [sub_mul (lagDigit d _)]
    rw [(lag_summable hs.le hs' d).tsum_sub (hg.mul_left L).summable,(hg.mul_left L).tsum_eq]
    have hp := sub_pos.mpr hs'
    field_simp

theorem radialPairLaw_proof : radialPairLaw := by
  intro d L hL hL'
  rw [lag_abel d L hL hL']
  have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r hr' hr using ⟨hr,hr'⟩
  constructor
  · intro h
    have ht : Tendsto (fun r : ℝ ↦ r^2) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow 2,?_⟩
      exact he.mono fun r hr ↦ pow_lt_one₀ hr.1.le hr.2 (by decide : (2:ℕ) ≠ 0)
    have hh := (h.comp ht).mul (hi.pow (d+2))
    rw [one_pow,mul_one] at hh
    apply hh.congr'
    filter_upwards [he] with r hr
    rw [digitFourierLaw_proof d r hr.1.le hr.2, Complex.ofReal_re]
    simp only [Function.comp_apply]
    ring
  · intro h
    have hs : Tendsto (fun s : ℝ ↦ √s) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.sqrt,?_⟩
      filter_upwards [he] with s hh
      exact (sqrt_lt' zero_lt_one).mpr (by simpa using hh.2)
    have hh := (h.comp hs).div ((tendsto_nhdsWithin_iff.mp hs).1.pow (d+2)) (by simp)
    rw [one_pow,div_one] at hh
    apply hh.congr'
    filter_upwards [he,hs.eventually he] with s h₁ h₂
    simp only [Pi.div_apply,Function.comp_apply]
    rw [digitFourierLaw_proof d _ h₂.1.le h₂.2,Complex.ofReal_re,sq_sqrt h₁.1.le]
    have hp := h₂.1
    field_simp

end RokickiConstant

#print axioms RokickiConstant.radialPairLaw_proof
