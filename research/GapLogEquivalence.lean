/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLogTransport

/-! # A fixed logarithmic packet modulus detects positive upper switch frequency -/

open Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem choose_window {K C δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, 0 < j ∧ K*(1/2^j + C*(K/2^j)^2) < δ/4 := by
  have ht : Tendsto (fun j : ℕ ↦ (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h₁ : Tendsto (fun j : ℕ ↦ (1:ℝ)/2^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ : Tendsto (fun j : ℕ ↦ K/2^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h := (h₁.add ((h₂.pow 2).const_mul C)).const_mul K
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  exact ((eventually_gt_atTop 0).and (h.eventually
    (gt_mem_nhds (show 0 < δ/4 by positivity)))).exists

private theorem switch_error {K C δ n w : ℝ} {j : ℕ} (hK : 0 < K)
    (hj : 0 < j) (hn : 0 < n) (hm : K*(1/2^j + C*(K/2^j)^2) < δ/4)
    (hw : w < δ/(8*K*j)*n) (hb : 1 ≤ δ/(8*K*j)*n) :
    K * (j*(w+1) + n/2^j + C*n*(K/2^j)^2) ≤ δ/2*n := by
  have ht : K*(j*(w+1)) ≤ δ/4*n := by
    have hh := add_le_add hw.le hb
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)) hK.le).trans_eq ?_
    field_simp
    ring
  rw [show n/2^j = n*(1/2^j) by ring]
  linarith only [ht, mul_lt_mul_of_pos_right hm hn]

theorem logScaleEquivalence_proof : logScaleEquivalence := by
  intro b hb
  constructor
  · rintro ⟨ζ,hζ,hw⟩
    exact log_success_of_switches hb hζ hw
  rintro ⟨A,δ,hA,hδ,hf⟩
  obtain ⟨C,hC,he⟩ := logScaleLaw_proof
  let K := 2*A
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨j,hj,hm⟩ := choose_window (K := K) (C := C) hδ
  let ζ := δ/(8*K*j)
  have hz : 0 < ζ := by unfold ζ; positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hz
  have hu := log_budget_uniform (K := K*b) (by positivity) (half_pos hδ)
  refine ⟨ζ,hz,(hf.and_eventually (he.and (hu.and ((eventually_gt_atTop 1).and
    (ht.eventually_ge_atTop 1))))).mono ?_⟩
  rintro N ⟨⟨L,_,hD,hQ⟩,hN,hU,hn,hzN⟩
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  change (2:ℝ)^L ≤ K*b*log N at hD
  obtain ⟨hL,hs⟩ := hU L hD
  have hv := (hN b L j hb hL).2
  have hd : (2:ℝ)^L / (2^j*b*log N) ≤ K / 2^j := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq (by ring)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
    (show 0 ≤ C*N by positivity)
  by_contra! hw
  have h₂ := switch_error hK hj (by positivity : 0 < (N:ℝ)) hm hw hzN
  let E := j*((switches b N:ℝ)+1) + N/2^j + C*N*(K/2^j)^2
  have h₃ : residueSum b N L / 2^L ≤ budget b N L + E := by
    unfold E
    linarith only [hv,h₁]
  rw [budget, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hD (show 0 ≤ E by unfold E; positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (b:ℝ)*log N by positivity)
  unfold E at h₃ h₄
  linarith only [h₃,h₄,h₅,hQ,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b)]

end RokickiConstant.GapCarry
