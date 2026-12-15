/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedPattern
import research.MixedClusterDivisor

/-! # Normalizing both minima and counting arbitrary mixed-return subsets -/

open Filter Finset
namespace RokickiConstant.MixedPower

private theorem vertical_pattern {k h : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ w ∈ F, w.1 = h ∧ w.2 ≤ k) : mixedPattern k F := by
  refine ⟨k+1, (Nat.lt_succ_self k).trans_le (Nat.le_self_pow (by decide) _),?_,?_,?_⟩
  · intro u hu v hv _
    rw [(hF u hu).1,(hF v hv).1]
  · intro u hu v hv w hw
    rw [(hF u hu).1,(hF v hv).1,(hF w hw).1]
    exact congrArg (· % (k+1)) (by ring)
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [← card_range (k+1)]
    apply card_le_card_of_injOn Prod.snd
    · exact fun w hw ↦ mem_range.mpr (Nat.lt_succ_of_le (hF w hw).2)
    · exact fun u hu v hv he ↦ Prod.ext ((hF u hu).1.trans (hF v hv).1.symm) he

private theorem translate_pattern {k : ℕ} {F : Finset (ℕ × ℕ)} (x y : ℕ)
    (hF : mixedPattern k F) :
    mixedPattern k (F.image fun w ↦ (x+w.1,y+w.2)) := by
  obtain ⟨P,hP,hrow,harea,hcard⟩ := hF
  refine ⟨P,hP,?_,?_,card_image_le.trans hcard⟩
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact fun he ↦ (hrow u hu v hv (Nat.add_left_cancel he)).add_left x
  · intro a ha b hb c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    let t := 3*x*y + x*(u.2+v.2+w.2) + y*(u.1+v.1+w.1)
    convert (harea u hu v hv w hw).add_right t using 1 <;> dsimp [t] <;> ring

theorem mixedCluster_of_divisor (h : mixedDivisorLaw) : mixedClusterLaw := by
  intro C
  filter_upwards [h (C+1)] with k hk n m hn F hF
  by_cases hne : F.Nonempty
  · obtain ⟨u,hu,hx⟩ := exists_min_image F Prod.fst hne
    obtain ⟨v,hv,hy⟩ := exists_min_image F Prod.snd hne
    by_cases hcol : ∀ w ∈ F, w.1 = u.1
    · exact vertical_pattern (fun w hw ↦ ⟨hcol w hw,(hF w hw).2.1⟩)
    push Not at hcol
    obtain ⟨w,hw,hw'⟩ := hcol
    let f (z : ℕ × ℕ) := (z.1-u.1,z.2-v.2)
    have he (z : ℕ × ℕ) (hz : z ∈ F) :
        mixedCell k (n+u.1) (m+v.2) (z.1-u.1) (z.2-v.2) := by
      obtain ⟨hi,hj,hh⟩ := hF z hz
      refine ⟨by omega, by omega, ?_⟩
      rwa [add_assoc, Nat.add_sub_of_le (hx z hz), add_assoc, Nat.add_sub_of_le (hy z hz)]
    have h₀ := he u hu
    have hr := he v hv
    rw [Nat.sub_self] at h₀ hr
    have hp := Nat.sub_pos_of_lt (lt_of_le_of_ne (hx w hw) (Ne.symm hw'))
    have hn' : n + u.1 ≤ (C+1)*k := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add hn (hF u hu).1
    obtain ⟨q,hq,h₂,hP,hall⟩ := hk _ _ _ _ _ _ hn' h₀ hr hp (he w hw)
    have hnorm : mixedPattern k (F.image f) := by
      apply aligned_pattern hq h₂ hP (hall _ _ h₀).1
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact ⟨(he a ha).1,(he a ha).2.1⟩
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact (hall _ _ (he a ha)).2
    have hback := translate_pattern u.1 v.2 hnorm
    rw [image_image, image_congr (g := id) (by
      intro z hz
      exact Prod.ext (Nat.add_sub_of_le (hx z hz)) (Nat.add_sub_of_le (hy z hz))), image_id] at hback
    exact hback
  exact vertical_pattern (h := 0) fun z hz ↦ (hne ⟨z,hz⟩).elim

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedCluster_of_divisor
