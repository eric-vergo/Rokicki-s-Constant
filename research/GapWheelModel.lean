/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelMass
import research.GapFoldResidue
import research.GapWheelTilt

/-! # Finite models meeting the two-gap budget with a fixed wheel -/

open Filter Finset
namespace RokickiConstant.GapCarry

private theorem bucket_bound {W : ℕ} (hw : 0 < W) {x : ℝ} (hx : 300*(W:ℝ) ≤ x)
    (k b : ℕ) (hb : b < 2) (a : Fin W) :
    (49/50)*modelBucket x W k b ≤ W*geometricPair x (modelValue W k b a.val) := by
  have hW : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hx₀ : 200 ≤ x := by linarith
  have hx₁ : 2 < x := by linarith
  have hx' : 0 < x := by linarith
  have hr : 0 ≤ 1-2/x := sub_nonneg.mpr ((div_le_iff₀ hx').mpr (by linarith))
  have hr' : 1-2/x ≤ 1 := sub_le_self _ (by positivity)
  have hr₀ : (49/50:ℝ) ≤ (1-2/x)^(3*W) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(2/x)) (3*W))
    push_cast
    field_simp
    linarith
  unfold modelBucket
  rw [mul_sum]
  have he (j : ℕ) (hj : j ∈ range W) :
      (49/50)*geometricPair x (6+4*(k*W+j)+2*b) ≤ geometricPair x (modelValue W k b a.val) := by
    let s := 2*W+a.val-j
    have := mem_range.mp hj
    have hs : s ≤ 3*W := by unfold s; omega
    have hu := hr₀.trans (pow_le_pow_of_le_one hr hr' hs)
    refine (mul_le_mul_of_nonneg_right hu (geometric_nonneg hx₀ _)).trans ?_
    have h := geometric_shift hx₁ (k*W+j) b s hb
    rw [show k*W+j+s=(k+2)*W+a.val by rw [add_mul]; unfold s; omega] at h
    exact h
  exact (sum_le_sum he).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

private theorem model_ratio {Q v M q Z : ℝ} (hQ : 0 ≤ Q) (_hv : 0 ≤ v)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hZ : 99/100 ≤ Z) (he : (49/50)*Q ≤ M*q) :
    (Q*v/Z)^2/q ≤ (Q/Z)*(5/4)/(6/5)*(M*v^2) := by
  have hz : 0 < Z := by linarith
  rcases hq.eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  rw [div_le_iff₀ h]
  have hu : Q ≤ (5/4)/(6/5)*Z*(M*q) := by
    have hh := mul_le_mul_of_nonneg_right hZ (mul_nonneg hM h.le)
    linarith
  have := mul_le_mul_of_nonneg_right hu (show 0 ≤ Q*v^2 by positivity)
  field_simp
  linarith

theorem wheelModelLaw_proof : wheelModelLaw := by
  intro W hw x hx
  have hW : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hx₀ : 200 ≤ x := by linarith
  have hm := modelMass_limit (by linarith : 2 < x) hw
  filter_upwards [hm.eventually_const_le (by norm_num : (99:ℝ)/100 < 1)]
    with K hK w hp ht hv
  let Z := modelMass x W K
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 99/100) hK
  have hq (k b) : 0 ≤ modelBucket x W k b := sum_nonneg fun _ _ ↦ geometric_nonneg hx₀ _
  refine ⟨fun k b _ a ↦ div_nonneg (mul_nonneg (hq _ _) (hp _ _)) hz.le,?_,?_⟩
  · unfold modelLaw
    simp_rw [← sum_div,← mul_sum,ht,mul_one]
    exact div_self hz.ne'
  have hb (k : ℕ) (b : ℕ) (h : b ∈ range 2) :
      (∑ a : Fin W, (modelLaw x K w k b a)^2 / geometricPair x (modelValue W k b a.val))
        ≤ modelBucket x W k b/Z*(5/4) := by
    refine (sum_le_sum (fun a _ ↦ model_ratio (hq k b) (hp b a) (Nat.cast_nonneg W)
      (geometric_nonneg hx₀ _) hK (bucket_bound hw hx k b (mem_range.mp h) a))).trans ?_
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hv b) (by
      have := hq k b
      positivity : 0 ≤ modelBucket x W k b/Z*(5/4)/(6/5))).trans_eq ?_
    ring
  refine (sum_le_sum fun k _ ↦ sum_le_sum (hb k)).trans_eq ?_
  simp_rw [← sum_mul,← sum_div]
  change Z / Z * (5/4) = _
  rw [div_self hz.ne',one_mul]

end RokickiConstant.GapCarry
