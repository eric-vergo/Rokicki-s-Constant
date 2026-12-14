/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicCollisionTargets

/-! # Normality from collisions at dyadic sample sizes -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- Increasing the sample to at most twice its size can decrease the collision
ratio by at most a factor of four. Both samples count every start. -/
theorem collisionRatio_le_four_mul (d : ℕ → Bit) (K : ℕ) {N M : ℕ}
    (hn : 0 < N) (h : N ≤ M) (hm : M ≤ 2 * N) :
    collisionRatio d K N ≤ 4 * collisionRatio d K M := by
  unfold collisionRatio
  rw [mul_left_comm, mul_sum (a := (4 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun w _ ↦ ?_
  have hc : count d w N ≤ count d w M :=
    card_le_card (filter_subset_filter _ (range_mono h))
  have hp : 0 < M := hn.trans_le h
  have hr : (count d w N : ℝ) / N ≤ 2 * ((count d w M : ℝ) / M) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : (count d w N : ℝ) ≤ count d w M := by exact_mod_cast hc
    have h₂ : (M : ℝ) ≤ 2 * N := by exact_mod_cast hm
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (by positivity) hr 2

/-- The next dyadic sample supplies a successful growing diagonal. -/
theorem dyadicCollision.diagonal {d : ℕ → Bit} (h : dyadicCollision d) :
    collisionDiagonal d (fun N ↦ Nat.log 2 N + 1) := by
  let k (N : ℕ) := Nat.log 2 N + 1
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [eventually_ge_atTop (2 ^ j)] with N hN
    exact Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (by decide)
      (by have := Nat.two_pow_pos j; omega)).2 hN)
  refine ⟨hk, fun c hc ↦ ?_⟩
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop (half_pos hc))
  filter_upwards [(h.comp hk).eventually (gt_mem_nhds (half_pos hc)),
    ht.eventually_ge_atTop 4, eventually_gt_atTop 0] with N hsmall h4 hn
  have hkN : 0 < k N := Nat.succ_pos _
  have hm : 2 ^ k N ≤ 2 * N := by
    rw [show k N = Nat.log 2 N + 1 from rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ hn.ne'
  have hbound := collisionRatio_le_four_mul d (k N) hn
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le hm
  have hlog : log (collisionRatio d (k N) (2 ^ k N)) < c / 2 * k N :=
    (div_lt_iff₀ (by positivity : 0 < (k N : ℝ))).mp hsmall
  have hpos : 0 < collisionRatio d (k N) (2 ^ k N) :=
    lt_of_lt_of_le (by positivity) (collisionRatio_ge_of_card d _ _)
  have hupper := (log_lt_iff_lt_exp hpos).mp hlog
  change 4 ≤ exp (c / 2 * k N) at h4
  refine hbound.trans ((mul_le_mul h4 hupper.le hpos.le (exp_pos _).le).trans_eq ?_)
  rw [← exp_add, show c / 2 * k N + c / 2 * k N = c * k N by ring]

theorem dyadicCollisionLaw_proof : dyadicCollisionLaw :=
  fun _ h ↦ h.diagonal.normal

/-- Subexponential equal-word counts at dyadic samples would prove normality of ρ. -/
theorem isNormal_rokickiConstant_of_dyadicCollision
    (h : dyadicCollision (fun i ↦ (rokickiDigit i : Bit))) : rokickiConstant.IsNormal 2 :=
  exists_collisionDiagonal_iff_rokickiConstant.mp ⟨_, h.diagonal⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.dyadicCollisionLaw_proof
#print axioms RokickiConstant.GapWords.isNormal_rokickiConstant_of_dyadicCollision
