/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftAmplitude

/-! # A constant binary reading and distinct higher-base scales -/

open Filter Topology
namespace RokickiConstant.GapModel
open Switch

private lemma response_ne (i : ℕ) : 2 / (i+3:ℝ) - 1 ≠ 0 :=
  ne_of_lt (sub_neg.mpr ((div_lt_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) i])))

theorem responseLaw_proof : responseLaw := by
  intro z a hz ha hf
  constructor
  · constructor
    · apply continuous_pi
      intro j
      have hb : 2 ≤ (j+3:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have he (s) : higherSum (switched z a s) j =
          (∑' n, entry (j+3) z n) + (∑' n, entry (j+3) a n) +
            (2/(j+3:ℝ)-1) * ∑' n, entry (j+3) (sent a s) n :=
        (moved_sum hz ha hb s).tsum_eq
      simp_rw [he]
      exact continuous_const.add (continuous_const.mul (continuous_sent ha hb))
    intro s
    obtain ⟨f,hf',hpos⟩ := extraction_of_frequently_atTop hf
    have hd (n : ℕ) : (delta a s (f n):ℝ) ≠ 0 := by
      have := (hpos n).ne'
      cases h : s (f n) <;> simp [delta,h,this]
    refine ⟨fun n ↦ toggle s (f n),?_,?_,?_⟩
    · apply tendsto_pi_nhds.mpr
      intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hf'.tendsto_atTop.eventually_gt_atTop j] with n hn
      simp [toggle,hn.ne]
    · intro n i
      apply sub_ne_zero.mp
      rw [moved_diff hz ha]
      exact mul_ne_zero (response_ne i) (div_ne_zero (hd n) (by positivity))
    · intro i j hij
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤
        (i+3:ℝ)/(j+3)) ((div_lt_one (by positivity)).mpr (by gcongr))
      have hfn : Tendsto (fun n ↦ f n + 1) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ Nat.le_succ _) hf'.tendsto_atTop
      have ht := (hpow.comp hfn).const_mul ((2/(j+3:ℝ)-1)/(2/(i+3:ℝ)-1))
      rw [mul_zero] at ht
      refine ht.congr fun n ↦ ?_
      simp only [Function.comp_apply,moved_diff hz ha,div_pow]
      have := hd n
      have := response_ne i
      field_simp
  · intro s
    have h := moved_sum hz ha (le_refl 2) s
    norm_num only [show (2:ℝ)/2-1 = 0 by norm_num,zero_mul,add_zero] at h
    exact h

end RokickiConstant.GapModel
