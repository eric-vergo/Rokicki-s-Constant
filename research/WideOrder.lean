/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WideOrderScale

/-! # Every sufficiently good presentation has a large doubling order -/

open Filter Real Topology
namespace RokickiConstant.MixedPower
open Stammer

private theorem period_bound {D n q P : ℕ} (hf : 2^n * q = D) (hq : 0 < q)
    (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q]) :
    n * log 2 ≤ log D ∧ log D ≤ (n:ℝ) + P := by
  have hpow : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have hq' : q ≤ 2^P := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  have hl := log_le_log (by exact_mod_cast hq : (0:ℝ) < q)
    (show (q:ℝ) ≤ (2:ℝ)^P by exact_mod_cast hq')
  have h₁ : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [log_pow] at hl
  rw [← hf, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity)
      (by positivity), log_pow]
  constructor
  · linarith
  · nlinarith

theorem wideOrder_of_rate (h : powerRateLaw) : wideOrderLaw := by
  intro ε hε
  obtain ⟨C,hC,hh⟩ := h ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hh.and order_scale)
  let B := max 2 (4*C*4^8)
  have hb : 2 ≤ B := le_max_left _ _
  have hb₀ : 0 < B := by linarith
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (isLittleO_log_rpow_rpow_atTop (47/6:ℝ)
    (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero.comp ht
  refine ⟨B,hb₀,?_⟩
  filter_upwards [ht.eventually_ge_atTop 8, (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2 * K), eventually_gt_atTop 0,
    hs.eventually (gt_mem_nhds (show 0 < 1/B by positivity))] with D ht₁ ht₂ hk hd hs' a he
  change 8 ≤ log D at ht₁
  change 1 ≤ log (log D) at ht₂
  change 2 * (K:ℝ) ≤ log D at hk
  have hd' : 0 < log D := by linarith
  have hl : 0 < log (log D) := by linarith
  let q := ordCompl[2] D
  let n := D.factorization 2
  have hq : 0 < q := Nat.ordCompl_pos 2 hd.ne'
  have hf : 2^n * q = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have hbnd (P : ℕ) (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q]) :
      log D ^ (1/6 : ℝ) ≤ B * log (log D) ^ (47/6 : ℝ) * P := by
    obtain ⟨h₀,h₁⟩ := period_bound hf hq hp hm
    by_cases hpn : P ≤ n
    · have ht' : log D ≤ 2*n := by
        linarith only [h₁, show (P:ℝ) ≤ n by exact_mod_cast hpn]
      have hn : K ≤ n := by exact_mod_cast (show (K:ℝ) ≤ n by linarith)
      obtain ⟨hgrid, hscale⟩ := hK n hn
      have ho : (oddPrime n : ℝ) ^ (1/6 : ℝ) ≤ C * log (oddPrime n) ^ 8 * P := by
        by_contra! hs₀
        have ha := (hgrid q P hq hp hm hs₀).1 a
        rw [show (q:ℝ) * 2^n = D by rw [mul_comm]; exact_mod_cast hf] at ha
        exact ha.not_ge he
      refine (hscale _ C P ht₁ hC (by positivity) h₀ ht' ho).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity)
    · have hn : (n:ℝ) ≤ P := by exact_mod_cast (show n ≤ P by omega)
      have hh₁ := rpow_le_self_of_one_le (by linarith : 1 ≤ log D)
        (by norm_num : (1/6 : ℝ) ≤ 1)
      have hh₂ : 2 ≤ B * log (log D) ^ (47/6 : ℝ) :=
        hb.trans (le_mul_of_one_le_right hb₀.le (one_le_rpow ht₂ (by norm_num)))
      linarith only [h₁, hn, hh₁, mul_le_mul_of_nonneg_right hh₂ (Nat.cast_nonneg P)]
  refine ⟨?_,hbnd⟩
  change 1 < q
  by_contra! hq'
  have hh₁ := hbnd 1 one_pos (by rw [show q = 1 by omega]; decide)
  change log (log D) ^ (47/6 : ℝ) / log D ^ (1/6 : ℝ) < 1/B at hs'
  rw [div_lt_div_iff₀ (by positivity) hb₀] at hs'
  rw [Nat.cast_one] at hh₁
  linarith only [hh₁,hs']

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.wideOrder_of_rate
