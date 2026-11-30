/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeThresholdRemainderTargets
import research.PrimeCountThresholds
import research.ReplacementSectionThresholds

/-! # Tails of prime-count threshold series -/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant.ErdosPrimeSeries

/-- A decreasing summable weight losing a factor four upon doubling the index has
tail at most twice the length of the first dyadic block times its initial weight. -/
theorem tail_le_of_doubling {f : ℕ → ℝ} {h : ℕ} (hf : Summable f)
    (hm : Antitone f) (hd : ∀ m ≥ h, f (2 * m) ≤ f m / 4) :
    (∑' n, f (n + h)) ≤ 2 * h * f h := by
  let g (n : ℕ) := f (n + h + h)
  have hs : Summable g := hf.comp_injective (fun _ _ hh ↦ by omega)
  have he : Summable (fun n ↦ g (2 * n)) := hs.comp_injective (fun _ _ hh ↦ by omega)
  have ho : Summable (fun n ↦ g (2 * n + 1)) := hs.comp_injective (fun _ _ hh ↦ by omega)
  have ht : Summable (fun n ↦ f (n + h)) := (summable_nat_add_iff h).2 hf
  have hd' (n : ℕ) : g (2 * n) ≤ f (n + h) / 4 := by
    simpa only [g, show 2 * n + h + h = 2 * (n + h) by omega] using hd (n + h) (by omega)
  have hd'' (n : ℕ) : g (2 * n + 1) ≤ f (n + h) / 4 :=
    (hm (by omega : 2 * n + h + h ≤ 2 * n + 1 + h + h)).trans (hd' n)
  have h₁ := he.tsum_le_tsum hd' (ht.div_const 4)
  have h₂ := ho.tsum_le_tsum hd'' (ht.div_const 4)
  rw [tsum_div_const] at h₁ h₂
  have hg := tsum_even_add_odd he ho
  have hsum := ht.sum_add_tsum_nat_add h
  have hb : (∑ n ∈ range h, f (n + h)) ≤ h * f h := by
    calc
      _ ≤ ∑ _n ∈ range h, f h := sum_le_sum fun n _ ↦ hm (by omega)
      _ = _ := by simp
  change _ + (∑' n, g n) = _ at hsum
  linarith

private theorem scaled_primeCount {a : ℕ} (ha : 0 < a) :
    Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime (a * x) : ℝ) * log x / x)
      atTop (𝓝 (a : ℝ)) := by
  have ht : Tendsto (fun x : ℕ ↦ a * x) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ Nat.le_mul_of_pos_left x ha) tendsto_id
  have h₁ := (ErdosResidueTargets.tendsto_count_mul_log_div.comp ht).mul_const (a : ℝ)
  have h₂ := (ErdosResidueTargets.tendsto_count_div.comp ht).mul_const ((a : ℝ) * log a)
  have h := h₁.sub h₂
  simp only [one_mul, zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [Function.comp_apply, Nat.cast_mul, log_mul ha' hx']
  field_simp
  ring

/-- Each fixed proportional interval contains a number of primes tending to infinity,
with the right endpoint included and the left endpoint excluded. -/
theorem tendsto_primeCounting_interval {a : ℕ} (ha : 0 < a) :
    Tendsto (fun x : ℕ ↦ ((a + 1) * x).primeCounting - (a * x).primeCounting) atTop atTop := by
  have hg := (scaled_primeCount (a := a + 1) (by omega)).sub (scaled_primeCount ha)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at hg
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun b ↦ ?_
  have hb := (hl.const_mul ((b : ℝ) + 2)).eventually_lt (tendsto_const_nhds (x := (1/2 : ℝ)))
    (by norm_num)
  have hg' := hg.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [hb, hg', eventually_ge_atTop 2] with x h₁ h₂ hx
  by_contra! hh
  have hcount : Nat.count Nat.Prime ((a + 1) * x) ≤ Nat.count Nat.Prime (a * x) + b + 1 := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ] at hh
    split at hh <;> split at hh <;> omega
  have hcount' : (Nat.count Nat.Prime ((a+1)*x) : ℝ) ≤ Nat.count Nat.Prime (a*x) + b + 1 := by
    exact_mod_cast hcount
  have hn := div_nonneg (log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega)))
    (Nat.cast_nonneg x)
  change ((b : ℝ) + 2) * (log (x : ℝ) / x) < 1 / 2 at h₁
  simp only [mul_div_assoc] at h₂
  nlinarith

private noncomputable def mass (k j : ℕ) : ℝ :=
  1 / 2 ^ (j * 2 ^ k).primeCounting

private theorem mass_pos (k j : ℕ) : 0 < mass k j := by unfold mass; positivity

private theorem mass_antitone (k : ℕ) : Antitone (mass k) := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.monotone_primeCounting (Nat.mul_le_mul_right _ hij)))

private theorem mass_summable {k : ℕ} (hk : 1 ≤ k) : Summable (mass k) :=
  (summable_nat_add_iff 1).mp (hasSum_thresholdMass hk).summable

private theorem tendsto_mass_ratio {a : ℕ} (ha : 0 < a) :
    Tendsto (fun k ↦ mass k (a + 1) / mass k a) atTop (𝓝 0) := by
  have ht := (tendsto_primeCounting_interval ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two)
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).comp ht).congr fun k ↦ ?_
  have hc := Nat.monotone_primeCounting (Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ a))
  simp only [Function.comp_apply, inv_pow, mass]
  rw [pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hc]
  field_simp

private theorem eventually_mass_doubling :
    ∀ᶠ k : ℕ in atTop, ∀ j ≥ 1, mass k (2*j) ≤ mass k j / 4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_primeCounting_interval (a := 1) one_pos)
    (eventually_ge_atTop 2))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two)
    (eventually_ge_atTop N)] with k hk
  intro j hj
  have h := hN (j * 2 ^ k) (hk.trans (Nat.le_mul_of_pos_left _ hj))
  change 2 ≤ ((1 + 1) * (j * 2 ^ k)).primeCounting - (1 * (j * 2 ^ k)).primeCounting at h
  simp only [one_add_one_eq_two, one_mul] at h
  have hpow := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
    (show (j * 2 ^ k).primeCounting + 2 ≤ (2 * j * 2 ^ k).primeCounting by
      rw [mul_assoc]; omega)
  rw [pow_add] at hpow
  unfold mass
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  norm_num at hpow ⊢
  exact hpow

/-- A uniform tail bound, simultaneous in the first omitted threshold. -/
theorem eventually_threshold_tsum_le : ∀ᶠ k : ℕ in atTop, ∀ h : ℕ,
    (∑' n, thresholdMass k (h + n)) ≤ 2 * (h + 1 : ℕ) * thresholdMass k h := by
  filter_upwards [eventually_ge_atTop 1, eventually_mass_doubling] with k hk hd
  intro h
  have ht := tail_le_of_doubling (mass_summable hk) (mass_antitone k)
    (h := h + 1) (fun j hj ↦ hd j (by omega))
  simpa only [thresholdMass, mass, show ∀ n, h + n + 1 = n + (h + 1) by omega] using ht

private theorem tendsto_relative_tail_zero {a : ℕ} (ha : 0 < a) :
    Tendsto (fun k ↦ (∑' n, mass k (n + (a + 1))) / mass k a) atTop (𝓝 0) := by
  have h := (tendsto_mass_ratio ha).const_mul (2 * (a + 1 : ℕ) : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
    (tsum_nonneg fun n ↦ (mass_pos _ _).le) (mass_pos _ _).le) ?_ h
  filter_upwards [eventually_ge_atTop 1, eventually_mass_doubling] with k hk hd
  have hb := tail_le_of_doubling (mass_summable hk) (mass_antitone k)
    (h := a + 1) (fun j hj ↦ hd j (by omega))
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hb (mass_pos k a).le

private theorem relative_remainder (w : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ 1) (hz : w 0 = 1)
    (h : ℕ) :
    Tendsto (fun k ↦ (∑' n, w n * thresholdMass k (h + n)) / thresholdMass k h)
      atTop (𝓝 1) := by
  let r (k n : ℕ) := w (n + 1) * mass k (n + (h + 1 + 1))
  have hb (k n : ℕ) : ‖r k n‖ ≤ mass k (n + (h + 1 + 1)) := by
    change ‖w (n+1) * _‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (mass_pos _ _).le]
    exact mul_le_of_le_one_left (mass_pos _ _).le (hw _)
  have hs {k : ℕ} (hk : 1 ≤ k) : Summable (fun n ↦ mass k (n + (h + 1 + 1))) :=
    (summable_nat_add_iff _).2 (mass_summable hk)
  have hn {k : ℕ} (hk : 1 ≤ k) : Summable (fun n ↦ ‖r k n‖) :=
    (hs hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hb k)
  have ht : Tendsto (fun k ↦ (∑' n, r k n) / mass k (h + 1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_
      (tendsto_relative_tail_zero (a := h+1) (by omega))
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [norm_div, Real.norm_of_nonneg (mass_pos _ _).le]
    exact div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm (hn hk)).trans
      ((hn hk).tsum_le_tsum (hb k) (hs hk))) (mass_pos _ _).le
  have ht' := ht.const_add 1
  rw [add_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hr (n : ℕ) : w (n + 1) * thresholdMass k (h + (n + 1)) = r k n := by
    simp only [r, thresholdMass, mass, show h + (n + 1) + 1 = n + (h + 1 + 1) by omega]
  have hf : Summable (fun n ↦ w n * thresholdMass k (h + n)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [hr] using (hn hk).of_norm
  rw [hf.tsum_eq_zero_add, add_zero, hz, one_mul, add_div, div_self (show thresholdMass k h ≠ 0 from (mass_pos k (h + 1)).ne')]
  simp_rw [hr]
  rfl

/-- Relative first-term asymptotic for all fixed positive threshold tails. -/
theorem positiveThresholdRemainders : PositiveThresholdRemainders := by
  intro h
  simpa using relative_remainder (fun _ ↦ 1) (by simp) rfl h

/-- Relative first-term asymptotic for all fixed alternating threshold tails. -/
theorem alternatingThresholdRemainders : AlternatingThresholdRemainders := by
  intro h
  exact relative_remainder (fun n ↦ (-1) ^ n) (by simp) (by simp) h

end RokickiConstant.ErdosPrimeSeries
