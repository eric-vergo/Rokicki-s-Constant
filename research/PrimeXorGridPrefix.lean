/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorGridTargets

/-! # Sampling all prefixes at a given bit length on a quadratic grid -/

open Finset Filter Topology
namespace RokickiConstant.PrimeXor.Grid
open DampedRace

def cut (L q : ℕ) := min (q * mesh L) (2^L)

noncomputable def probe (f : ℕ → ℕ → ℝ) (L q : ℕ) : ℝ :=
  ((∑ n ∈ range (cut L q), f L n) / (2:ℝ)^L)^2

noncomputable def total (f : ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ q ∈ range (L^2), probe f L q

theorem total_nonneg (f : ℕ → ℕ → ℝ) (L : ℕ) : 0 ≤ total f L :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem prefix_limit (f : ℕ → ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (hf : ∀ L n, |f L n| ≤ A*L) (ht : Tendsto (total f) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, f (depth N) n) / N) atTop (𝓝 0) := by
  have hu := ((ht.sqrt.add (tendsto_const_div_atTop_nhds_zero_nat A)).const_mul 2).comp log_steps
  simp only [Real.sqrt_zero,zero_add,mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [eventually_gt_atTop 0] with N hn
  let L := depth N
  have hl : 0 < L := Nat.succ_pos _
  have hs : N < 2^L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb : 2^L ≤ 2*N := by
    rw [show L = Nat.log 2 N+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  let q := N / mesh L
  have hm : 0 < mesh L := Nat.succ_pos _
  have hq : q ∈ range (L^2) := by
    rw [mem_range,show q = N / mesh L from rfl,Nat.div_lt_iff_lt_mul hm]
    exact hs.trans (Nat.lt_mul_div_succ _ (by positivity))
  have he : cut L q = q * mesh L := min_eq_left ((Nat.div_mul_le_self _ _).trans hs.le)
  have hc : cut L q ≤ N := he.trans_le (Nat.div_mul_le_self _ _)
  have hr : (N-cut L q)*L^2 ≤ 2^L := by
    rw [he,show q = N / mesh L from rfl,← Nat.mod_eq_sub_div_mul]
    have hh : N % mesh L ≤ 2^L/L^2 := Nat.le_of_lt_succ (Nat.mod_lt _ hm)
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hh
  have h₁ : |∑ n ∈ range (cut L q), f L n| ≤ Real.sqrt (total f L) * 2^L := by
    have he' : probe f L q ≤ total f L := single_le_sum (f := probe f L) (fun _ _ ↦ sq_nonneg _) hq
    rw [← div_le_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < (2:ℝ)^L)]
    rw [← abs_div,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt he'
  have h₂ : |∑ n ∈ range (N-cut L q), f L (cut L q+n)| ≤ (A/L) * 2^L := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦ hf _ _).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_range]
    have hh : ((N-cut L q : ℕ) : ℝ) * (L:ℝ)^2 ≤ 2^L := by exact_mod_cast hr
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hh ha)
  change ‖(∑ n ∈ range N, f L n)/(N:ℝ)‖ ≤ 2*(Real.sqrt (total f L)+A/L)
  rw [Real.norm_eq_abs,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hc,sum_range_add]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

end RokickiConstant.PrimeXor.Grid
