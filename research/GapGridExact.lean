/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridExactTargets

/-! # Matching lower and upper rates for individual rational differences -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

theorem wheel_exact {M N : ℕ} {x : ℕ → ℕ} {r : ℚ}
    (h : wheelOutput M N x (primeSeries+r))
    (hi : ∃ᶠ i in atTop, primes i < x i) : exactRate x := by
  obtain ⟨_,_,hp,_,hb,hs,hq,hu⟩ := h
  have he : logarithmicRaises x := by
    refine ⟨⟨Eventually.of_forall fun i ↦ (hp i).1,hi⟩,1,one_pos,?_⟩
    filter_upwards [hb 1 one_pos,loglog_grows.eventually_ge_atTop 1] with i hh hl
    have hv := sub_nonneg.mpr (Nat.cast_le.mpr (hp i).1 : (primes i:ℝ) ≤ x i)
    rw [abs_of_nonneg hv]
    exact (le_mul_of_one_le_right hv hl).trans hh
  have hl := individualRateLaw_proof x _ hs he r (by ring)
  have ht : Tendsto (fun n : ℕ ↦ (edits x primes n:ℝ)*log (log n)/n)
      atTop (nhds (log 2)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_,fun c hc ↦ ?_⟩
    · obtain ⟨d,hcd,hd⟩ := exists_between hc
      filter_upwards [hl d hd,eventually_gt_atTop 0] with n hn hn'
      have hn₀ : 0 < (n:ℝ) := by positivity
      exact (lt_div_iff₀ hn₀).mpr ((mul_lt_mul_of_pos_right hcd hn₀).trans_le hn)
    · obtain ⟨d,hd,hcd⟩ := exists_between hc
      filter_upwards [hu d hd,eventually_gt_atTop 0] with n hn hn'
      have hn₀ : 0 < (n:ℝ) := by positivity
      exact (div_lt_iff₀ hn₀).mpr (hn.trans_lt (mul_lt_mul_of_pos_right hcd hn₀))
  have hz : Tendsto (fun n : ℕ ↦ (primeEdits x n:ℝ)*log (log n)/n)
      atTop (nhds 0) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_,fun c hc ↦ ?_⟩
    · filter_upwards [loglog_grows.eventually_ge_atTop 0] with n hn
      exact hc.trans_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) (Nat.cast_nonneg _))
    · obtain ⟨d,hd,hcd⟩ := exists_between hc
      filter_upwards [hq d hd,eventually_gt_atTop 0] with n hn hn'
      have hn₀ : 0 < (n:ℝ) := by positivity
      exact (div_lt_iff₀ hn₀).mpr (hn.trans_lt (mul_lt_mul_of_pos_right hcd hn₀))
  have hd := ht.sub hz
  rw [sub_zero] at hd
  refine ⟨ht,hd.congr' (Eventually.of_forall fun n ↦ ?_)⟩
  simp only [edit_split,Nat.cast_add]
  ring

theorem exactIntervalLaw_proof : exactIntervalLaw := by
  intro M N hM
  obtain ⟨a,b,hab,hs⟩ := wheelIntervalLaw_proof (4*M) (N+1) (by positivity)
  have ha : primeSeries ≤ a := by
    obtain ⟨_,_,_,hv,_,_,ht,_⟩ := hs a ⟨le_rfl,hab.le⟩
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hv i).1) (by positivity)) ht.summable).trans_eq ht.tsum_eq
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  have h₁ : c-primeSeries < b-primeSeries := by linarith
  obtain ⟨r,hr,hnd⟩ := exists_rat_off_grid h₁ 0
  refine ⟨c-primeSeries,b-primeSeries,by linarith,h₁,⟨r,hr,by simpa using hnd⟩,?_⟩
  rintro q ⟨hq,hq'⟩ hn
  obtain ⟨x,hx⟩ := hs (primeSeries+q) ⟨by linarith,by linarith⟩
  have hx' := hx
  obtain ⟨hm,_,hv,_,_,ht,_,hu⟩ := hx'
  have hi := frequent_between hm (fun i ↦ (hv i).1) ht
    (by simpa using hn) (hu (log 2+1) (by linarith))
  exact ⟨x,hx,reading_eq (fun i ↦ (hv i).2.of_dvd (dvd_mul_right ..)),hi,
    wheel_exact hx (hi.mono fun _ h ↦ h.1)⟩

end RokickiConstant.GapModel.MovingMod
