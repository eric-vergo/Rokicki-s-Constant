/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassRate

/-! # Uniform centered discrepancy for every reduced-class weight -/

open Finset Filter Real Erdos696
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Binary

variable (q : ℕ) [NeZero q]

theorem weightedLeadLaw_proof : weightedLeadLaw q := by
  intro w hw
  let F := fun n ↦ ∑ j ∈ range n, w (coprimePrimeUnit q j)
  let M := 1 + ∑ u, |w u|
  have hM : 0 < M := by unfold M; positivity
  have hl (n : ℕ) : |F n| ≤ M * n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm M]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range n) (f := fun j ↦ |w (coprimePrimeUnit q j)|)
        (g := fun _ ↦ M) fun j _ ↦
          (single_le_sum (f := fun u ↦ |w u|) (fun _ _ ↦ abs_nonneg _)
            (mem_univ (coprimePrimeUnit q j))).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨C,c,hC,hc,h⟩ := progressionLaw_proof q 1 zero_lt_one
  have he : ∀ᶠ n : ℕ in atTop, |F n| ≤ (M*C) * swError c n := by
    filter_upwards [h,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (q:ℝ)] with n hn hq
    have hi := hn q (NeZero.pos q) dvd_rfl (by simpa using hq)
    have hf : F n = ∑ u : (ZMod q)ˣ, w u *
        (count q n q (u : ZMod q).val - main q n / q.totient) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hw,zero_mul,sub_zero,F,class_sum]
    rw [hf,mul_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one :
      ∑ u, |w u| ≤ M) (mul_nonneg hC.le (swError_nonneg (by positivity) c)))
    rw [sum_mul]
    refine sum_le_sum fun u _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi _ (ZMod.val_coe_unit_coprime u)) (abs_nonneg _)
  obtain ⟨D,d,hD,hd,_,hu⟩ := exists_eventually_uniform_sw (f := F) ⟨M,hM,hl⟩
    ⟨M*C,c,by positivity,hc,eventually_atTop.mp he⟩
  have ht : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp; omega) tendsto_id
  refine ⟨1+3*D,d,by linarith,hd,?_⟩
  filter_upwards [ht.eventually hu,eventually_gt_atTop 0] with n hn hn' i hi
  refine (hn i hi).trans ?_
  rw [swError,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
  have hlog : log n ≤ log (3*n) :=
    log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (exp_monotone (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hlog)
      (neg_nonpos.mpr hd.le))) (by positivity) (by positivity)

theorem balanced_lead (w : (ZMod q)ˣ → Fin 2) (h : balanced w) : leadLaw (digits w) :=
  weightedLeadLaw_proof q (fun u ↦ if w u = 1 then -1 else 1) h

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.weightedLeadLaw_proof
#print axioms RokickiConstant.PrimeClass.balanced_lead
