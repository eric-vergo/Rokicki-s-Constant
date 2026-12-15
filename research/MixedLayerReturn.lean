/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarReturn
import research.MixedLayerSpacing
import research.MixedLayers

/-! # A remote edge bounds the number of nearby displacements -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

theorem mixedLayer_of_grid (h : Stammer.proportionalGridLaw) (hs : jointSizeLaw) :
    mixedLayerLaw := by
  intro δ hδ C
  obtain ⟨M,hM⟩ := eventually_atTop.mp hs
  let B : ℕ := ⌈32/δ⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mixedFarWitness_of_grid h (C*B))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (B*(N+1))] with
    H hH hlarge n J hn hJ k u v hne huv
  obtain ⟨hk,hn',hle⟩ := far_scales hδ hlarge hn hJ
  have hh := lift_height_edge hδ (hM J (hH.trans hJ)) hle huv
  have near {a b : ℕ × ℕ} (he : heightEdge δ H k n a b) : mixedEdge k n a b :=
    lift_height_edge hδ (hM H hH) le_rfl he
  obtain ⟨m,hm⟩ := huv
  obtain ⟨q,P,hP,hb,-,h₂,hq,hd,-⟩ := hN k (by omega) n _ hn' hle u v hne
    (hm u (by simp)).1 (hm u (by simp)).2.1 (hm v (by simp)).1 (hm v (by simp)).2.1 hh
  have hp : 0 < P := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hP
  refine ⟨P,hP,fun F hF ↦ layer_estimate hp ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨a,b,hab,rfl⟩ := hF x hx
    obtain ⟨m',ha,hb⟩ := near hab
    obtain ⟨ha₁,ha₂,-⟩ := ha
    obtain ⟨hb₁,hb₂,-⟩ := hb
    simp only [radius,offsetVector]
    omega
  · intro x hx y hy
    obtain ⟨a,b,hab,rfl⟩ := hF x hx
    obtain ⟨c,d,hcd,rfl⟩ := hF y hy
    exact hd a b c d (near hab) (near hcd)
  · intro x hx y hy hxy
    obtain ⟨a,b,hab,rfl⟩ := hF x hx
    obtain ⟨c,d,hcd,rfl⟩ := hF y hy
    exact hb.trans_lt (vector_spacing hq h₂ (near hab) (near hcd) hxy)

theorem mixedLayerCluster_of_vectors (h : mixedLayerLaw) : mixedLayerClusterLaw := by
  intro δ hδ C
  filter_upwards [h δ hδ C] with H hH n J hn hJ k u v hne huv
  obtain ⟨P,hP,hf⟩ := hH n J hn hJ u v hne huv
  refine ⟨P,hP,?_⟩
  intro m F hh a ha G
  refine ⟨?_,hf G ?_⟩
  · apply card_image_of_injective
    intro w t he
    simp only [offsetVector,Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  · intro d hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    refine ⟨w,a,⟨m,?_⟩,rfl⟩
    intro z hz
    apply hh z
    rcases mem_insert.mp hz with rfl|hz'
    · exact hw
    · exact mem_singleton.mp hz' ▸ ha

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedLayer_of_grid
#print axioms RokickiConstant.MixedPower.mixedLayerCluster_of_vectors
