/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitMomentVariance

/-! # Descent from any two positive raw orders -/

open Filter Topology Finset
namespace RokickiConstant.Angular.Raw

theorem twoOrderLaw_proof : twoOrderLaw := by
  intro a ha m l hm hl h₁ h₂ j hj J hJ
  let R := J.sup id + 1
  let k := l-j
  have hr : ∀ u ∈ J, u < R := fun u hu ↦ Nat.lt_succ_of_le (le_sup (f := id) hu)
  have ht := mixed_limit ha (k := k) hr (by rwa [hJ, Nat.add_sub_of_le hj])
  have hu (p : ℕ) (hp : moment a p) :
      Tendsto (fun z ↦ mixed a ∅ R p z.1 z.2) scales (𝓝 1) :=
    mixed_limit ha (by simp) (by simpa)
  have hv := ((((hu l h₂).sub_const 1).const_mul (m:ℝ)).sub
    (((hu m h₁).sub_const 1).const_mul (l:ℝ))).const_mul (((2:ℝ)^J.card * 2^k)^2)
  simp only [sub_self,mul_zero] at hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hst := (Metric.tendsto_nhds.mp ht (ε/2) (by positivity)).and
    (hv.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity)))
  obtain ⟨M,hM⟩ := (eventually_curry_iff.mp hst).exists
  filter_upwards [eventually_gt_atTop 0,hM] with N hN hh
  have he : dist (avg (anchor a J) N) (mixed a J R k M N) < ε/2 := by
    rw [dist_comm,Real.dist_eq]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    exact (mixed_variance ha hm hl J R k M hN).trans_lt hh.2
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he hh.1).trans_eq (add_halves _))

theorem oneOrderLaw_proof : oneOrderLaw := by
  intro a ha m hm
  exact twoOrderLaw_proof a ha 1 m (by decide) hm

end RokickiConstant.Angular.Raw

#print axioms RokickiConstant.Angular.Raw.twoOrderLaw_proof
#print axioms RokickiConstant.Angular.Raw.oneOrderLaw_proof
