/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitFourier

/-! # Fixed-lag counting bounds give lower bounds for angular coefficients -/

open Filter Topology Real Finset
namespace RokickiConstant

private theorem zero_mode_bounds {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < (energyMode r 0).re ∧ (energyMode r 0).re ≤ (1-r^2)⁻¹ := by
  rw [digitFourierLaw_proof _ r hr.le hr', Complex.ofReal_re]
  have hs := pow_lt_one₀ hr.le hr' (by decide : (2:ℕ) ≠ 0)
  have h := lag_summable (sq_nonneg r) hs 0
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r) hs
  constructor
  · apply mul_pos (by positivity)
    apply h.tsum_pos (fun i ↦ mul_nonneg (lagDigit_bounds _ i).1 (by positivity)) 0
    norm_num [lagDigit,rokickiDigit,Nat.nth_prime_one_eq_three]
  · apply le_trans _ (hg.tsum_eq.le)
    apply le_trans _ (h.tsum_le_tsum (fun i ↦
      mul_le_of_le_one_left (by positivity) (lagDigit_bounds _ i).2) hg.summable)
    exact mul_le_of_le_one_left
      (tsum_nonneg fun i ↦ mul_nonneg (lagDigit_bounds _ i).1 (by positivity))
      (pow_le_one₀ hr.le hr'.le)

theorem radial_scale_tendsto :
    Tendsto (fun r : ℝ ↦ 1/(1-r)) (𝓝[<] 1) atTop := by
  simp_rw [one_div]
  apply tendsto_inv_nhdsGT_zero.comp (f := fun r : ℝ ↦ 1-r)
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)),
    by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr (show r < 1 from hr)⟩

private theorem radial_shell {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1)
    (n : ℕ) (hn : n = ⌈1/(1-r)⌉₊) :
    1 ≤ n * (1-r^2) ∧ exp (-16) ≤ r^(4*n) := by
  have hp : 0 < r := by linarith
  have hx := sub_pos.mpr hr'
  have hl := (div_le_iff₀ hx).mp (show 1/(1-r) ≤ (n:ℝ) from hn.symm ▸ Nat.le_ceil _)
  have hu : (n:ℝ) < 1/(1-r)+1 := hn.symm ▸ Nat.ceil_lt_add_one (by positivity)
  have hu' := (lt_div_iff₀ hx).mp (show (n:ℝ)-1 < 1/(1-r) by linarith)
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _))
  · have hlog : -2*(1-r) ≤ log r := by
      apply le_trans _ (one_sub_inv_le_log_of_pos hp)
      have hi : r⁻¹ ≤ 1+2*(1-r) := by
        rw [inv_le_iff_one_le_mul₀ hp]
        nlinarith
      linarith
    rw [← Real.log_le_log_iff (exp_pos _) (pow_pos hp _),Real.log_exp,Real.log_pow]
    push_cast
    linarith only [hu',hp,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]

private theorem shell_contribution {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d n : ℕ) :
    (#{i ∈ Ico n (2*n-d) | rokickiDigit i = 1 ∧ rokickiDigit (i+d) = 1} : ℝ) * r^(4*n)
      ≤ (energyMode r d).re := by
  rw [digitFourierLaw_proof d r hr.le hr',Complex.ofReal_re]
  let S := {i ∈ Ico n (2*n-d) | rokickiDigit i = 1 ∧ rokickiDigit (i+d) = 1}
  have hs := lag_summable (sq_nonneg r) (pow_lt_one₀ hr.le hr' (by decide : (2:ℕ) ≠ 0)) d
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum S (fun i _ ↦
    mul_nonneg (lagDigit_bounds d i).1 (by positivity))) (by positivity : 0 ≤ r^(d+2)))
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',h₁,h₂⟩ := mem_filter.mp hi
  have := mem_Ico.mp hi'
  simp only [lagDigit,h₁,h₂,Nat.cast_one,one_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one hr.le hr'.le (by omega)

theorem uniformMode_of_shell
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A → c * n ≤ (d:ℝ)^(1+ε) *
        (#{i ∈ Ico n (2*n-d) | rokickiDigit i = 1 ∧ rokickiDigit (i+d) = 1} : ℝ)) :
    digitUniformModeLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c * exp (-16),by positivity,fun A hA ↦ ?_⟩
  have ht := tendsto_nat_ceil_atTop.comp radial_scale_tendsto
  filter_upwards [ht.eventually (hs A hA),radial_scale_tendsto.eventually_ge_atTop 1,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with r hn hr1 hr' hr d hd hh
  change 1/2 < r at hr
  change r < 1 at hr'
  have hp : 0 < r := by linarith
  have hx := sub_pos.mpr (pow_lt_one₀ hp.le hr' (by decide : (2:ℕ) ≠ 0))
  let n := ⌈1/(1-r)⌉₊
  have hh' : (d:ℝ) ≤ (log n)^A := hh.trans (rpow_le_rpow (log_nonneg hr1)
    (log_le_log (by linarith) (Nat.le_ceil _)) hA)
  have hb := hn d hd hh'
  have hmul := shell_contribution hp hr' d n
  obtain ⟨h₁,h₂⟩ := radial_shell hr.le hr' n rfl
  have hm : c * exp (-16) ≤ (d:ℝ)^(1+ε) * ((1-r^2)*(energyMode r d).re) := by
    calc
      _ ≤ c * exp (-16) * (n * (1-r^2)) := le_mul_of_one_le_right (by positivity) h₁
      _ = (c*n) * exp (-16) * (1-r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hb h₂ (exp_pos _).le (by positivity)) hx.le
      _ = _ := by dsimp only [Function.comp_apply, n]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hx.le) (by positivity)
  obtain ⟨hz,hz'⟩ := zero_mode_bounds hp hr'
  refine ⟨hm,hz,hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [div_eq_mul_inv,mul_comm (1-r^2)]
  apply mul_le_mul_of_nonneg_left _ ((show (0:ℝ) ≤ _ by positivity).trans hmul)
  exact (le_inv_comm₀ hx hz).mpr hz'

theorem fixedMode_of_uniform (h : digitUniformModeLaw) (ε : ℝ) (hε : 0 < ε) :
    digitModeLowerLaw (1+ε) := by
  obtain ⟨c,hc,hu⟩ := h ε hε
  refine ⟨c,hc,fun d hd ↦ ?_⟩
  filter_upwards [hu 1 zero_le_one,
    (tendsto_log_atTop.comp radial_scale_tendsto).eventually_ge_atTop (d:ℝ)] with r hr hh
  exact hr d hd (by simpa using hh)

end RokickiConstant

#print axioms RokickiConstant.uniformMode_of_shell
#print axioms RokickiConstant.fixedMode_of_uniform
