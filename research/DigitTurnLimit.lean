/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnLimitTargets
import research.DigitTurn
import research.DigitCesaro

/-! # From normalized angular modes to correlations and back -/

open Filter Topology Finset Real
namespace RokickiConstant.Angular

private theorem mean_abel {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1) {L : ℝ}
    (hb : ∀ i, |a i - L| ≤ 1) :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, a i) / N) atTop (𝓝 L) ↔
      Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 L) := by
  have trans {α : Type} {l : Filter α} {f g : α → ℝ} (he : ∀ᶠ x in l, f x - L = g x) :
      Tendsto f l (𝓝 L) ↔ Tendsto g l (𝓝 0) := by
    constructor
    · intro h
      exact ((show Tendsto (fun x ↦ f x - L) l (𝓝 0) by simpa using h.sub_const L)).congr' he
    · intro h
      have hh : Tendsto (fun x ↦ g x + L) l (𝓝 L) := by simpa using h.add_const L
      exact hh.congr' (he.mono fun x hx ↦ by simp [← hx])
  apply Iff.trans _ (Iff.trans (Tauber.bounded_iff hb) _)
  · apply trans
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hp : (0:ℝ) < n := by positivity
    field_simp
  · symm
    apply trans
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with s hs' hs
    change 0 < s at hs
    change s < 1 at hs'
    have hg := hasSum_geometric_of_lt_one hs.le hs'
    simp_rw [sub_mul (a _)]
    rw [(Tauber.bounded_summable ha hs.le hs').of_norm.tsum_sub (hg.mul_left L).summable,
      (hg.mul_left L).tsum_eq]
    have hp := sub_pos.mpr hs'
    field_simp

private theorem power_limit {F : ℝ → ℂ} {L : ℝ} {k m : ℕ} (hk : 0 < k) (b : ℝ → ℝ)
    (he : ∀ r : ℝ, 0 < r → r < 1 → F r = ((b (r^k) * r^m : ℝ) : ℂ)) :
    Tendsto F (𝓝[<] 1) (𝓝 (L:ℂ)) ↔ Tendsto b (𝓝[<] 1) (𝓝 L) := by
  have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hu : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r hr' hr using ⟨hr,hr'⟩
  constructor
  · intro h
    have hs : Tendsto (fun s : ℝ ↦ s^((k:ℝ)⁻¹)) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,hu.mono fun s hs ↦ rpow_lt_one hs.1.le hs.2
        (by positivity : 0 < (k:ℝ)⁻¹)⟩
      simpa using hi.rpow_const (Or.inl (by norm_num : (1:ℝ) ≠ 0)) (p := (k:ℝ)⁻¹)
    have hd := ((Complex.continuous_re.tendsto _).comp h).div (hi.pow m) (by simp)
    rw [one_pow,div_one,Complex.ofReal_re] at hd
    apply (hd.comp hs).congr'
    filter_upwards [hu,hs.eventually hu] with s hs' hr
    simp only [Function.comp_apply,Pi.div_apply,he _ hr.1 hr.2,Complex.ofReal_re,
      rpow_inv_natCast_pow hs'.1.le hk.ne']
    exact mul_div_cancel_right₀ _ (pow_pos hr.1 _).ne'
  · intro h
    have ht : Tendsto (fun r : ℝ ↦ r^k) (𝓝[<] 1) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow k,
        hu.mono fun _ hr ↦ pow_lt_one₀ hr.1.le hr.2 hk.ne'⟩
    have hh := ((h.comp ht).mul (hi.pow m)).ofReal
    rw [one_pow,mul_one] at hh
    exact hh.congr' (hu.mono fun r hr ↦ (he r hr.1 hr.2).symm)

theorem turnLimitLaw_proof : turnLimitLaw := by
  intro a ha J hj L hL
  have hb (n : ℕ) : |∏ j ∈ J, a (n+j)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ ha _)
  unfold productMean
  rw [mean_abel hb hL]
  apply power_limit (m := J.card + ∑ u ∈ J, u) (card_pos.mpr ⟨0,hj⟩)
  intro r hr hr'
  rw [turnProductLaw_proof a ha J hj r hr.le hr']
  congr 1
  ring

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.turnLimitLaw_proof
