/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerRateTargets
import research.ProportionalGrid

/-! # Restricted exponent one uniformly in the odd multiplier -/

open Filter Real Topology
namespace RokickiConstant.Stammer

private theorem order_index {X n P C ε : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ log X)
    (hn : X / (2 * log X) ≤ n) (hp : 0 ≤ P) (hε : 0 < ε)
    (hc : 4/ε ≤ C) (hs : C * log X ^ 8 * P < X ^ (1/6 : ℝ)) :
    P < ε/2 * n := by
  have hlog : 0 < log X := zero_lt_one.trans_le hl
  have hl' : log X ≤ log X ^ 8 := le_self_pow₀ hl (by decide)
  rw [div_le_iff₀ (by positivity)] at hn
  have hh : 4/ε * log X * P < n * (2 * log X) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul hc hl' hlog.le
      ((by positivity : 0 ≤ 4/ε).trans hc)) hp)
      (hs.trans_le ((rpow_le_self_of_one_le hx (by norm_num)).trans hn))
  field_simp at hh
  linarith

private theorem absolute_error {n q P k : ℕ} {ε : ℝ} {a : ℤ} (hq : 0 < q)
    (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q])
    (hs : (P:ℝ) + k < ε * n)
    (he : 1 / (2:ℝ)^k ≤ |q * (2:ℝ)^n * rokickiConstant - a|) :
    1 / (2:ℝ) ^ ((1+ε)*n) < |rokickiConstant - a / (q * 2^n)| := by
  have hpow : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have hq' : q ≤ 2^P := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  have hpos : 0 < (q:ℝ) * 2^n := by positivity
  have ht : (2:ℝ)^k * (q * (2:ℝ)^n) < (2:ℝ)^((1+ε)*n) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ (2:ℝ)^P by exact_mod_cast hq')
        (by positivity)) (by positivity)) ?_
    rw [← pow_add, ← pow_add, ← rpow_natCast]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    linarith
  have heq : rokickiConstant - a / (q * 2^n) =
      (q * (2:ℝ)^n * rokickiConstant - a) / (q * 2^n) := by field_simp
  rw [heq, abs_div, abs_of_pos hpos]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right he hpos.le)
  rw [div_div]
  exact one_div_lt_one_div_of_lt (by positivity) ht

private theorem rounded_upper {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    powerGridError n q ^ ((n:ℝ)⁻¹) ≤ 1/2 := by
  have hpos : 0 < (q:ℝ) * 2^n := by positivity
  have heq : rokickiConstant - round (q * 2^n * rokickiConstant) / (q * 2^n) =
      (q * (2:ℝ)^n * rokickiConstant - round (q * 2^n * rokickiConstant)) / (q * 2^n) := by
    field_simp
  have hu : powerGridError n q ≤ (1/2:ℝ)^n := by
    rw [powerGridError, heq, abs_div, abs_of_pos hpos, div_pow, one_pow]
    refine (div_le_div_of_nonneg_right (abs_sub_round _) hpos.le).trans ?_
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ (2:ℝ)^n by positivity)]
  exact (rpow_le_rpow (abs_nonneg _) hu (by positivity)).trans_eq
    (pow_rpow_inv_natCast (by norm_num) hn.ne')

theorem powerRate_of_proportionalGrid (h : proportionalGridLaw) : powerRateLaw := by
  intro ε hε
  obtain ⟨C,hC,hh⟩ := h (ε/2) (by positivity)
  let B := max C (4/ε)
  have hB : C ≤ B := le_max_left _ _
  refine ⟨B,hC.trans_le hB,?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    oddPrime_strictMono.tendsto_atTop)
  filter_upwards [hh, proportional_index_lower, ht.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hi hl hn₀ q P hq hp hm hs
  have h1 : (1:ℝ) ≤ oddPrime n := by exact_mod_cast oddPrime_pos n
  have ho := order_index h1 hl hi (Nat.cast_nonneg P) hε (le_max_right _ _) hs
  have hk : (P:ℝ) + ⌊ε/2*n⌋₊ < ε*n := by
    linarith only [ho, Nat.floor_le (by positivity : 0 ≤ ε/2*n)]
  have hs' := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (show 0 ≤ log (oddPrime n)^8 by positivity))
      (Nat.cast_nonneg P)) hs
  have he (a : ℤ) := absolute_error hq hp hm hk (hn q P hq hp hm hs' a)
  refine ⟨fun a ↦ lt_of_le_of_lt ?_ (he a), ?_, rounded_upper hn₀ hq⟩
  · apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (1+ε), rpow_mul (by norm_num), rpow_natCast]
    exact rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)) (by positivity)
  · unfold powerGridError
    refine le_trans ?_ (rpow_le_rpow (by positivity) (he _).le (by positivity))
    rw [div_rpow (by norm_num) (by norm_num), one_rpow,
      div_rpow (by norm_num) (by positivity), one_rpow, ← rpow_mul (by norm_num),
      mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

theorem movingGridRate_of_rate (h : powerRateLaw) : movingGridRateLaw := by
  intro q P hp ht
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hc : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (1 + ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hh := (continuousAt_const.rpow (continuousAt_const.add continuousAt_id)
        (Or.inl (by norm_num)) : ContinuousAt (fun ε : ℝ ↦ (1 / 2 : ℝ) ^ (1 + ε)) 0).tendsto
      rw [add_zero, Real.rpow_one] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    obtain ⟨ε,hbε,hε⟩ :=
      ((hc.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    obtain ⟨C,hC,h₀⟩ := h ε hε
    filter_upwards [hp,h₀,ht.eventually (gt_mem_nhds (by positivity : 0 < 1/C))]
      with n hn he hs
    have hx : (0:ℝ) < oddPrime n := by exact_mod_cast oddPrime_pos n
    rw [div_lt_div_iff₀ (by positivity) hC] at hs
    exact hbε.trans_le (he _ _ hn.1 hn.2.1 hn.2.2 (by linarith only [hs])).2.1
  · filter_upwards [hp,eventually_gt_atTop 0] with n hn hn₀
    exact (rounded_upper hn₀ hn.1).trans_lt hb

theorem fixedPowerRate_of_moving (h : movingGridRateLaw) : fixedPowerRateLaw := by
  intro q hq
  let r := ordCompl[2] q
  let k := q.factorization 2
  have hf : 2^k * r = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hf; omega)
  have ho : r.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hq.ne').symm
  let P := orderOf (ZMod.unitOfCoprime 2 ho.symm)
  have hm : 0 < P ∧ 2^P ≡ 1 [MOD r] := rootGrid_order_period hr ho
  have ht : Tendsto (fun n ↦ log (oddPrime n)^8 * P / (oddPrime n : ℝ) ^ (1/6 : ℝ))
      atTop (𝓝 0) := by
    have hu := ((isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
      (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp oddPrime_strictMono.tendsto_atTop)).mul_const
        (P:ℝ)
    simpa only [Function.comp_def, Real.rpow_natCast, div_mul_eq_mul_div, zero_mul] using hu
  have hs := (h (fun _ ↦ r) (fun _ ↦ P) (Eventually.of_forall fun _ ↦ ⟨hr,hm⟩) ht).comp
    (tendsto_add_atTop_nat k)
  have hu := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
  have he := hs.rpow hu (Or.inl (by norm_num))
  rw [add_zero, rpow_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by positivity
  have hmul : (r:ℝ) * 2^(n+k) = q * (2:ℝ)^n := by
    rw [← hf, pow_add]
    push_cast
    ring
  have herr : powerGridError (n+k) r = powerGridError n q := by
    unfold powerGridError
    rw [hmul]
  dsimp only [Function.comp_apply]
  rw [herr, ← rpow_mul (show 0 ≤ powerGridError n q from abs_nonneg _)]
  congr 1
  push_cast
  field_simp

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerRate_of_proportionalGrid
#print axioms RokickiConstant.Stammer.movingGridRate_of_rate
#print axioms RokickiConstant.Stammer.fixedPowerRate_of_moving
