/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassUniformTargets
import research.external.PrimeClassRate

/-! # Total class discrepancy before choosing a weight -/

open Filter Finset Real Erdos696
namespace RokickiConstant.PrimeClass

variable (q : ℕ) [NeZero q]

noncomputable def tally (n : ℕ) (u : (ZMod q)ˣ) : ℝ :=
  count q n q (u : ZMod q).val

noncomputable def variation (n : ℕ) : ℝ :=
  ∑ u : (ZMod q)ˣ, |tally q n u - n / (q.totient:ℝ)|

theorem tally_total (n : ℕ) : ∑ u : (ZMod q)ˣ, tally q n u = (n:ℝ) := by
  simpa [tally] using (class_sum (q:=q) (fun _ ↦ 1) n).symm

theorem variation_le (n : ℕ) (t : ℝ) :
    |variation q n| ≤ 2 * ∑ u : (ZMod q)ˣ, |tally q n u - t| := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have ht : ∑ _u : (ZMod q)ˣ, |t - n / (q.totient:ℝ)| =
      |∑ u : (ZMod q)ˣ, (t - tally q n u)| := by
    rw [sum_sub_distrib,tally_total,sum_const,sum_const,card_univ,
      ZMod.card_units_eq_totient,nsmul_eq_mul,nsmul_eq_mul,
      ← abs_of_nonneg hp.le,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
  unfold variation
  rw [abs_of_nonneg (by positivity),two_mul]
  refine le_trans (b := ∑ u : (ZMod q)ˣ,
    (|tally q n u - t| + |t - n / (q.totient:ℝ)|)) (sum_le_sum fun u _ ↦
      abs_sub_le _ _ _) ?_
  rw [sum_add_distrib,ht]
  refine add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_)
  exact sum_le_sum fun _ _ ↦ (abs_sub_comm _ _).le

theorem variation_bound :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n,
      |variation q i| ≤ K*n*exp (-c * sqrt (log n)) := by
  have hlin (n : ℕ) : |variation q n| ≤ 2*n := by
    refine (variation_le q n 0).trans_eq ?_
    have ht (u : (ZMod q)ˣ) : 0 ≤ tally q n u := by unfold tally count; positivity
    simp only [sub_zero,abs_of_nonneg (ht _),tally_total]
  obtain ⟨C,c,hC,hc,h⟩ := progressionLaw_proof q 1 zero_lt_one
  have hpt : ∀ᶠ n : ℕ in atTop, |variation q n| ≤
      (2 * q.totient * C) * swError c n := by
    filter_upwards [h,log_top.eventually_ge_atTop (q:ℝ)] with n hn hq
    have hi := hn q (NeZero.pos q) dvd_rfl (by simpa using hq)
    refine (variation_le q n (main q n/q.totient)).trans <|
      (mul_le_mul_of_nonneg_left (sum_le_sum (s := (univ : Finset (ZMod q)ˣ))
        (fun u _ ↦ hi _ (ZMod.val_coe_unit_coprime u))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    ring
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  obtain ⟨D,d,hD,hd,_,hu⟩ := exists_eventually_uniform_sw (f := variation q)
    ⟨2,by norm_num,hlin⟩ ⟨2*q.totient*C,c,by positivity,hc,eventually_atTop.mp hpt⟩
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

theorem uniformLeadLaw_proof : uniformLeadLaw q := by
  obtain ⟨K,c,hK,hc,h⟩ := variation_bound q
  refine ⟨K,c,hK,hc,?_⟩
  filter_upwards [h] with n hn w hw he i hi
  have hs : ∑ j ∈ range i, w (coprimePrimeUnit q j) =
      ∑ u : (ZMod q)ˣ, w u * (tally q i u - i/(q.totient:ℝ)) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,he,zero_mul,sub_zero,tally,class_sum]
  rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((le_abs_self _).trans (hn i hi)))
  refine sum_le_sum fun u _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw u)

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.uniformLeadLaw_proof
#print axioms RokickiConstant.PrimeClass.variation_bound
