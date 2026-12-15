/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelTrace
import research.GapChannelProfile
import research.GapChannelDensity

/-! # One replacement with a prescribed set of rational full sums -/

open Filter Topology Finset
namespace RokickiConstant.GapModel
namespace Channel

lemma Frame.interval {M N : ℕ} (F : Frame M N) (k : ℕ) (d : Code) :
    ∃ l r : ℝ, l < r ∧ ∀ y ∈ Set.Icc l r,
      ∃ u : ℕ → ℕ, total (F.seq (Function.update d (k+2) u)) (k+2) = y := by
  let z := total (F.seq (Function.update d (k+2) 0)) (k+2)
  have hb : 2 ≤ k+2 := by omega
  obtain ⟨i,hi⟩ := eventually_atTop.mp (F.grows.eventually_ge_atTop k)
  have ha := positive k
  refine ⟨z,z+response (k+2) k * F.weight (k+2) i,
    lt_add_of_pos_right _ (mul_pos ha (F.weight_pos hb i)),?_⟩
  intro y hy
  have hv : (y-z)/response (k+2) k ∈ Set.Icc 0 (F.weight (k+2) i) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hy.1) ha.le,(div_le_iff₀ ha).mpr ?_⟩
    linarith [hy.2]
  obtain ⟨u,hu,hz,ht⟩ := fill (D := fun j ↦ radix (F.stage j)) i (F.weight_pos hb)
    (F.weight_zero hb) (by dsimp [radix]; positivity) (fun j hj ↦ F.ratio (hi j hj)) _ hv
  have h₀ (j) (h : F.stage j < k) := hz j (lt_of_not_ge (fun hj ↦ h.not_ge (hi j hj)))
  have hs := F.sum_limit (Function.update d (k+2) u) (Function.update d (k+2) 0) hb
  simp_rw [F.update d k u hu h₀,mul_left_comm _ (response (k+2) k),← mul_sum] at hs
  have he := tendsto_nhds_unique hs ((tendsto_const_nhds (x := response (k+2) k)).mul ht)
  rw [mul_div_cancel₀ _ ha.ne'] at he
  exact ⟨u,sub_left_inj.mp he⟩

theorem triangularLaw_proof : triangularLaw := by
  intro M N hm
  obtain ⟨W⟩ := wheel_exists (3*(4*M)) (N+1) (by positivity)
  let F : Frame (4*M) (N+1) := ⟨⟨by decide,by positivity,W⟩⟩
  refine ⟨F.seq,F.outputs,fun _ hb d e he ↦ F.triangular d e hb he,?_⟩
  intro b hb d
  obtain ⟨k,rfl⟩ : ∃ k, b = k+2 := ⟨b-2,by omega⟩
  exact F.interval k d

theorem patternLaw_proof : patternLaw := pattern_of_triangular triangularLaw_proof

end Channel

end RokickiConstant.GapModel
