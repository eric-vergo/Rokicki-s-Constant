/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedShared
import research.MixedSharedReturnTargets

/-! # Simultaneous return constraints at every sufficiently large height -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem mixedSharedReturn_of_size (h : mixedDisplacementLaw) (hs : jointSizeLaw) :
    mixedSharedReturnLaw := by
  intro δ hδ C
  let B : ℕ := ⌈32/δ⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h (C*B)).and (mixedEdgeExclusion_of_displacement h (C*B)))
  filter_upwards [hs,eventually_ge_atTop (B*(N+1))] with H hH hlarge n hn k E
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
  have hw (i j : ℕ) (hh : H ≤ max i j)
      (hhit : shiftHit i j (1 / |(2:ℝ)^i-3^j|^δ)) :
      shiftHit i j (1 / (2:ℝ)^(8*k)) := by
    obtain ⟨x,hx⟩ := hhit
    refine ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    apply le_trans _ (rpow_le_rpow (by positivity) (hH i j hh) hδ.le)
    rw [← rpow_mul (by norm_num),← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [show (k:ℝ) ≤ δ*H/16 from Nat.floor_le (by positivity)]
  have liftEdge (u v : ℕ × ℕ) (huv : E u v) : mixedEdge k n u v := by
    obtain ⟨m,hm⟩ := huv
    have hl (w : ℕ × ℕ) (hmem : w ∈ ({u,v} : Finset (ℕ × ℕ))) :
        mixedCell k n m w.1 w.2 := by
      obtain ⟨hi,hj,hmax,hh⟩ := hm w hmem
      exact ⟨hi,hj,hw _ _ hmax hh⟩
    exact ⟨m,hl u (by simp),hl v (by simp)⟩
  have hn' : n ≤ C*B*k := by
    rw [mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ hbound)
  obtain ⟨hd,he⟩ := hN k (by omega)
  obtain ⟨P,hP,hdet,-,hc⟩ := hd n hn'
  refine ⟨P,hP,fun u v w t hu hw ↦ hdet _ _ _ _ (liftEdge u v hu) (liftEdge w t hw),
    fun F hF ↦ hc F ?_,fun r s t hu hv ↦ he n hn' r s t (liftEdge _ _ hu) (liftEdge _ _ hv)⟩
  intro d hd
  obtain ⟨u,v,huv,hxy⟩ := hF d hd
  exact ⟨u,v,liftEdge u v huv,hxy⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedSharedReturn_of_size
