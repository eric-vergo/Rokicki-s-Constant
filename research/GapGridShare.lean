/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridConsequenceTargets

/-! # A positive-share test and its obstruction on sharp replacements -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

theorem positiveShareLaw_proof : positiveShareLaw := by
  rintro ⟨x,u,θ,δ,hx,he,hu,hθ,hδ,hf⟩ ⟨s,hs⟩
  have hr : (u:ℝ)-primeSeries = ↑(u-s) := by rw [Rat.cast_sub,hs]
  have h := failureRatioLaw_proof x u hx he _ hr hu θ hθ (depthAt θ)
    (Eventually.of_forall fun _ ↦ le_rfl)
  have h₀ := log_pos (by norm_num : (1:ℝ)<2)
  have hl := individualRateLaw_proof x u hx he _ hr (log 2/2) (by linarith)
  obtain ⟨n,hn,hg,hl',hn₀⟩ := (hf.and_eventually ((h.eventually
    (lt_mem_nhds (show 1-δ < 1 by linarith))).and (hl.and (eventually_gt_atTop 0)))).exists
  have hp : 0 < (edits x primes n:ℝ) := by
    by_contra! hz
    rw [hz.antisymm (Nat.cast_nonneg _),zero_mul] at hl'
    exact hl'.not_gt (by positivity)
  exact hn.not_gt ((lt_div_iff₀ hp).mp hg)

lemma raises_of_tiny {x : ℕ → ℕ} (hp : ∀ i, primes i ≤ x i)
    (hi : ∃ᶠ i in atTop, primes i < x i)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ((x i:ℝ)-primes i)*log (log i) ≤ ε*log i) :
    logarithmicRaises x := by
  refine ⟨⟨Eventually.of_forall hp,hi⟩,1,one_pos,?_⟩
  filter_upwards [hb 1 one_pos,loglog_grows.eventually_ge_atTop 1] with i hh hl
  have hv := sub_nonneg.mpr (Nat.cast_le.mpr (hp i) : (primes i:ℝ) ≤ x i)
  rw [abs_of_nonneg hv]
  exact (le_mul_of_one_le_right hv hl).trans hh

theorem wheelFailureLaw_proof : wheelFailureLaw := by
  intro M N hm
  obtain ⟨a,b,ha,hb,hr,hs⟩ := exactIntervalLaw_proof M N hm
  refine ⟨a,b,ha,hb,hr,fun r hq hn ↦ ?_⟩
  obtain ⟨x,hx,hd,hf,ht⟩ := hs r hq hn
  refine ⟨x,hx,hd,ht,fun θ hθ ↦ ?_⟩
  obtain ⟨_,_,hp,_,hg,hu,_,he⟩ := hx
  have hy := raises_of_tiny (fun i ↦ (hp i).1) (hf.mono fun _ h ↦ h.1) hg
  exact failureRatioLaw_proof x _ hu hy r (by ring) he θ hθ _ (Eventually.of_forall fun _ ↦ le_rfl)

end RokickiConstant.GapModel.MovingMod
