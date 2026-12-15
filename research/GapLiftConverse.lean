/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCover

/-! # Subcritical edits realize a Lebesgue null set of targets -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel
open ErdosPrimeSeries
namespace LiftCount

theorem volume_bound {A c b : ℝ} {m : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ b)
    (h : ∀ i ≥ m, shellBound A c b i) (q : ℚ) (j : ℕ) :
    let n := 2^j*m
    volume (slice A c m q) ≤ ENNReal.ofReal (exp (b*n) * (2*(A*(n+1)/2^n))) := by
  let n := 2^j*m
  let r : ℝ := A*(n+1)/2^n
  let I (z : ℝ) := Set.Icc (primeSeries+z-r) (primeSeries+z+r)
  have hm : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨S,hS,hs⟩ := prefixes hb h q j
  have hsub : slice A c m q ⊆ ⋃ z ∈ S, I z := by
    rintro y ⟨x,hx,hy⟩
    have hw : |y - primeSeries - partialRead x n| ≤ r :=
      tail_bound ha (fun i hi ↦ (hx.2 i (hm.trans hi)).1) hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hw
    exact Set.mem_iUnion₂.mpr ⟨_,hs x hx,by show _ ≤ y ∧ y ≤ _; constructor <;> linarith⟩
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S I)).trans ?_
  have hr (z : ℝ) : volume (I z) = ENNReal.ofReal (2*r) := by
    unfold I; rw [volume_Icc]; congr 1; ring
  simp only [hr, sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hS (by unfold r; positivity))

theorem volume_zero {A c b : ℝ} {m : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hl : b < log 2)
    (hm : 0 < m) (h : ∀ i ≥ m, shellBound A c b i) (q : ℚ) :
    volume (slice A c m q) = 0 := by
  let n := fun j : ℕ ↦ 2^j*m
  have ht : Tendsto (fun j ↦ (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f := fun j : ℕ ↦ 2^j) (fun _ ↦ Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have hv (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (log 2-b)
    (sub_pos.mpr hl)).comp ht
  have hw := ((hv 1).add (hv 0)).const_mul (2*A)
  rw [add_zero,mul_zero] at hw
  have hz := ENNReal.tendsto_ofReal hw
  rw [ENNReal.ofReal_zero] at hz
  apply le_bot_iff.mp
  apply ge_of_tendsto hz
  filter_upwards with j
  refine (volume_bound ha hb h q j).trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp only [Function.comp_def]
  rw [rpow_one,rpow_zero,show -(log 2-b)*(n j:ℝ) = b*n j - n j*log 2 by ring,
    exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  unfold n
  ring

end LiftCount
open LiftCount

theorem liftConverseLaw_proof : liftConverseLaw := by
  intro c hc h
  obtain ⟨b,hb,hl⟩ := exists_between h
  have hs (k : ℕ) : ∀ᶠ n : ℕ in atTop, shellBound ((k:ℝ)+1) c b n :=
    shell_words (by positivity) hc hb
  choose N hN using fun k ↦ eventually_atTop.mp (hs k)
  let U (k m : ℕ) (q : ℚ) := slice ((k:ℝ)+1) c (N k+m+1) q
  have hu : volume (⋃ k, ⋃ m, ⋃ q, U k m q) = 0 := by
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ measure_iUnion_null
      fun q ↦ volume_zero (by positivity) (hc.trans hb.le) hl (by omega) ?_ q
    exact fun i hi ↦ hN k i (by omega)
  refine measure_mono_null ?_ hu
  rintro y ⟨x,hx,⟨A,ha,hA⟩,hE⟩
  obtain ⟨k,hk⟩ := exists_nat_gt A
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hA.and hE)
  obtain ⟨q,hq⟩ := prefix_rat x (N k+m+1)
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr
    ⟨q,x,⟨hq,?_⟩,hx⟩⟩⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := hm i (by omega)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))),h₂⟩

end RokickiConstant.GapModel
