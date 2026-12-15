/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCollisionFinite
import research.GapSmallTail
import research.GapTailParity
import research.GapMeanScale

/-! # The small-tail sieve gives a strict gain in the conditional collision threshold -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem shift_gain {n x z C c B U P : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hc : 0 < c) (hc' : c ≤ 1) (hC' : 160*C*c ≤ 1)
    (hz : z ≤ c*x) (hz' : c*x ≤ z+1) (h₀ : 32 ≤ c*x)
    (hb : 0 ≤ B) (ht : B ≤ C*n*(2*c)^2) (hu : U ≤ (1+c)*(n*x))
    (he : 16*x*n - 8*U - 16*n + 16*z*n - 8*(3*x+2*z)*B ≤ 9*x^2*n*P) :
    8/9 + c/2 ≤ x*P := by
  have hw : 8*(3*x+2*z)*B ≤ c*x*n := by
    have hd : 8*(3*x+2*z) ≤ 40*x := by nlinarith
    refine (mul_le_mul hd ht hb (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hC' (show 0 ≤ c*x*n by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 9*x*n by positivity)
  linarith only [he,hu,hw,mul_le_mul_of_nonneg_right hz' hn.le,
    mul_le_mul_of_nonneg_right h₀ hn.le,show 0 ≤ c*x*n by positivity]

theorem phaseCollisionGap_proof : phaseCollisionGap := by
  classical
  obtain ⟨C,hC,hs⟩ := smallTailLaw_proof
  let c := 1/(160*C+1)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hC' : 160*C*c ≤ 1 := by
    unfold c
    rw [mul_one_div,div_le_one (by positivity)]
    linarith
  refine ⟨c/2,by positivity,?_⟩
  intro hq
  obtain ⟨t,ht,hp⟩ := rational_phase hq
  refine ⟨t,ht,?_⟩
  have hm := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  filter_upwards [hs,hp,hm.eventually_le_const (show 1 < 1+c by linarith),
    hl.eventually_ge_atTop 32,eventually_gt_atTop 1] with N hs' hp' hu h₀ hn
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let z := ⌊c*log N⌋₊
  have hz : (z:ℝ) ≤ c*log N := Nat.floor_le (by positivity)
  have ha := collision_shift_bound (show 0 < N by omega) ht hx hp' z
  refine shift_gain (by positivity) hx hc hc' hC' hz (Nat.lt_floor_add_one _).le
    h₀ (by positivity) ?_ ?_ ha
  · have hh := hs' 0 (Nat.zero_le _) (2*z) (by positivity)
    simp only [Nat.add_zero] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
    exact (div_le_iff₀ hx).mpr (by linarith)
  · rw [show ∑ i ∈ Ico N (2*N), gapTail i = primeTail (2*N)-primeTail N by
      simpa using sum_terminal N 0]
    simpa using (div_le_iff₀ (show 0 < (N:ℝ)*log N by positivity)).mp hu

theorem phaseCollisionCriterion_proof : phaseCollisionCriterion := by
  intro h
  by_contra hq
  obtain ⟨η,hη,hp⟩ := phaseCollisionGap_proof
  obtain ⟨t,ht,hu⟩ := hp hq
  exact h t ht (η/2) (by positivity) (hu.mono fun _ hh ↦ not_le.mpr (by linarith))

end RokickiConstant.GapCarry
