/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFar
import research.MixedFarPeriodTargets

/-! # Height ceilings from simultaneous returns -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem lift_height_edge {δ : ℝ} (hδ : 0 < δ) {J k n : ℕ}
    (hsize : ∀ i j : ℕ, J ≤ max i j → (2:ℝ)^((J:ℝ)/2) ≤ |(2:ℝ)^i-3^j|)
    (hle : k ≤ ⌊δ*J/16⌋₊) {u v : ℕ × ℕ} (huv : heightEdge δ J k n u v) :
    mixedEdge ⌊δ*J/16⌋₊ n u v := by
  let L := ⌊δ*J/16⌋₊
  have hw (i j : ℕ) (hh : J ≤ max i j)
      (hhit : shiftHit i j (1 / |(2:ℝ)^i-3^j|^δ)) :
      shiftHit i j (1 / (2:ℝ)^(8*L)) := by
    obtain ⟨x,hx⟩ := hhit
    refine ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    apply le_trans _ (rpow_le_rpow (by positivity) (hsize i j hh) hδ.le)
    rw [← rpow_mul (by norm_num),← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [show (L:ℝ) ≤ δ*J/16 from Nat.floor_le (by positivity)]
  obtain ⟨m,hm⟩ := huv
  have hl (w : ℕ × ℕ) (hmem : w ∈ ({u,v} : Finset (ℕ × ℕ))) :
      mixedCell L n m w.1 w.2 := by
    obtain ⟨hi,hj,hmax,hh⟩ := hm w hmem
    exact ⟨hi.trans hle,hj.trans hle,hw _ _ hmax hh⟩
  exact ⟨m,hl u (by simp),hl v (by simp)⟩

theorem far_scales {δ : ℝ} (hδ : 0 < δ) {C N n H J : ℕ}
    (hlarge : ⌈32/δ⌉₊*(N+1) ≤ H) (hn : n ≤ C*H) (hJ : H ≤ J) :
    N+1 ≤ ⌊δ*H/16⌋₊ ∧ n ≤ C*⌈32/δ⌉₊*⌊δ*H/16⌋₊ ∧ ⌊δ*H/16⌋₊ ≤ ⌊δ*J/16⌋₊ := by
  let B : ℕ := ⌈32/δ⌉₊
  let k := ⌊δ*H/16⌋₊
  have hC : 32 ≤ δ*B := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hk : N+1 ≤ k := by
    apply (Nat.le_floor ?_ : N+1 ≤ ⌊δ*H/16⌋₊)
    have hh : (B:ℝ)*(N+1) ≤ H := by exact_mod_cast hlarge
    push_cast
    linarith [mul_le_mul_of_nonneg_left hh hδ.le,
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (N:ℝ)+1)]
  have hbound : H ≤ B*k := by
    have hu : δ*H/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hv : (H:ℝ) ≤ B*k := by
      apply le_of_mul_le_mul_left _ hδ
      linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg k)]
    exact_mod_cast hv
  have hn' : n ≤ C*B*k := by
    rw [mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ hbound)
  have hle : k ≤ ⌊δ*J/16⌋₊ := Nat.floor_mono (by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) hδ.le)
      (by norm_num))
  exact ⟨hk,hn',hle⟩

theorem mixedFarPeriod_of_size (h : mixedFarStripLaw) (hs : jointSizeLaw) :
    mixedFarPeriodLaw := by
  intro δ hδ C
  obtain ⟨M,hM⟩ := eventually_atTop.mp hs
  let B : ℕ := ⌈32/δ⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (C*B))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (B*(N+1))] with H hH hlarge n J hn hJ k E u v hne huv
  obtain ⟨hk,hn',hle⟩ := far_scales hδ hlarge hn hJ
  have hh := lift_height_edge hδ (hM J (hH.trans hJ)) hle huv
  have near (a b : ℕ × ℕ) (he : E a b) : mixedEdge k n a b :=
    lift_height_edge hδ (hM H hH) le_rfl he
  obtain ⟨m,hm⟩ := huv
  obtain ⟨P,hP,hb,hd,hr⟩ := hN k (by omega) n _ hn' hle u v hne
    (hm u (by simp)).1 (hm u (by simp)).2.1 (hm v (by simp)).1 (hm v (by simp)).2.1 hh
  exact ⟨P,hP,hb,fun a b c d hab hcd ↦ hd _ _ _ _ (near a b hab) (near c d hcd),
    fun i j r he ↦ hr i j r (near _ _ he)⟩

theorem mixedFarHorizontal_of_period (h : mixedFarPeriodLaw) : mixedFarHorizontalLaw := by
  intro δ hδ C
  filter_upwards [h δ hδ C] with H hH n J hn hJ k u v hne huv i j r hr he
  obtain ⟨P,hP,-,-,hp⟩ := hH n J hn hJ u v hne huv
  exact hP.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd hr (hp i j r he)) _)

theorem mixedFarReturn_of_period (h : mixedFarPeriodLaw) : mixedFarReturnLaw := by
  intro δ hδ C
  filter_upwards [h δ hδ C] with H hH n J hn hJ k L u v hne huv
  obtain ⟨P,hP,hb,hd,-⟩ := hH n J hn hJ u v hne huv
  constructor
  · rw [show 28*k = 4*k*7 by omega,pow_mul]
    exact hP.trans_le (Nat.pow_le_pow_left hb _)
  · intro a b c d hab hcd Δ hnz
    have hdiv : P ∣ Δ.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hd a b c d hab hcd))
    exact hP.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdiv) _)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedFarPeriod_of_size
#print axioms RokickiConstant.MixedPower.mixedFarHorizontal_of_period
#print axioms RokickiConstant.MixedPower.mixedFarReturn_of_period
