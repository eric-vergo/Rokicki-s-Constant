/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingCover

/-! # Positive shell mass requires near-linear covering numbers -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem dimensionLaw_proof : dimensionLaw := by
  intro s hs ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (s/(1-s)))
  obtain ⟨hp,hk⟩ := max_lt_iff.mp hk
  have hk' : 0 < k := by exact_mod_cast hp
  let a := (k:ℝ) - s*((k+1:ℕ):ℝ)
  have ha : 0 < a := by
    have := (div_lt_iff₀ (sub_pos.mpr hs)).mp hk
    unfold a
    push_cast
    linarith
  obtain ⟨c,hc,hv⟩ := coverLaw_proof k hk' ε hε
  refine ⟨(c/2^k)^(a⁻¹),by positivity,?_⟩
  filter_upwards [hv,eventually_gt_atTop 1] with N hN hn δ hδ hd T ht
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hy : 0 < δ := pos_of_mul_pos_left (zero_lt_one.trans_le hδ) hl.le
  have hb : δ^a ≤ c/2^k :=
    (rpow_le_rpow hy.le hd ha.le).trans_eq (rpow_inv_rpow (by positivity) ha.ne')
  have he : ((1/δ)^s)^(k+1) * (2*(δ*log N))^k = δ^a * 2^k * log N^k := by
    unfold a
    rw [one_div,inv_rpow hy.le,rpow_sub hy,rpow_natCast,rpow_mul_natCast hy.le,
      mul_pow,mul_pow,inv_pow]
    ring
  apply hN _ (by positivity) T
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ht (k+1))
    (pow_le_pow_left₀ (by positivity) (show δ*log N + 1 ≤ 2*(δ*log N) by linarith) k)
    (by positivity) (by positivity)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hb) (by positivity)

end RokickiConstant.GapCarry
