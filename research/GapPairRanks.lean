/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairScale

/-! # A strict saving by assigning later ranks to scarce small values -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private def shiftSmall (a H j : ℕ) := if j < a then H-a+j else if j < H then j-a else j

private theorem shift_bound {x c : ℝ} (hc : 0 < c)
    {a H : ℕ} (ha : (a:ℝ) ≤ c*x) (hH : 8*x ≤ H) (h₀ : a ≤ H) (j : ℕ) :
    (shiftSmall a H j:ℝ) ≤ (1+c/8)*j - a + (if j < a then (H:ℝ) else 0) := by
  unfold shiftSmall
  by_cases h : j < a
  · rw [ite_eq_left h,ite_eq_left h,Nat.cast_add,Nat.cast_sub h₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [ite_eq_right h,ite_eq_right h]
  split
  · rw [Nat.cast_sub (not_lt.mp h)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  · rename_i h'
    have hh : 8*x ≤ j := hH.trans (Nat.cast_le.mpr (not_lt.mp h'))
    nlinarith only [ha,mul_le_mul_of_nonneg_left hh hc.le]

private theorem shifted_total {c C n x a H B U : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 72*C*c ≤ 1) (ha : c*x ≤ a+1) (hs : 8 ≤ c*x) (hH : H ≤ 9*x)
    (hb : 0 ≤ B) (hb' : B ≤ C*n*c^2) (hu : U ≤ (3/2+c/16)*(n*x)) :
    (1+c/8)*U - n*a + B*H + n ≤ (3/2-c/4)*(n*x) := by
  have ht : B*H ≤ c/8*(n*x) := by
    refine (mul_le_mul_of_nonneg_left hH hb).trans
      ((mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 9*x)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ c*x*n by positivity)]
  have hq : (1+c/8)*U ≤ (3/2+3*c/8)*(n*x) := by
    refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+c/8 by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [ht,hq,mul_le_mul_of_nonneg_left (show 3*(c*x)/4 ≤ a-1 by linarith) hn.le]

theorem pair_rank_gain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∃ f : ℕ → ℕ, Function.Injective f ∧
      ∑ i ∈ Ico N (2*N), ((f (halfPair i):ℝ)+1) ≤ (3/2-δ)*(N*log N) := by
  obtain ⟨C,hC,hb⟩ := halfPair_rare
  let c := 1/(72*C+1)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hC' : 72*C*c ≤ 1 := by
    unfold c
    rw [mul_one_div,div_le_one (by positivity)]
    linarith
  refine ⟨c/4,by positivity,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb,halfPair_mean.eventually_le_const (show 3/2 < 3/2+c/16 by linarith),
    (hl.const_mul_atTop hc).eventually_ge_atTop 8,hl.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with N hN hu hs hx hn
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  let a := ⌊c*log N⌋₊
  let H := ⌈8*log N⌉₊
  have ha : (a:ℝ) ≤ c*log N := Nat.floor_le (by positivity)
  have hH : 8*log N ≤ H := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ 9*log N := by
    unfold H
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*log N by positivity)]
  have h₀ : a ≤ H := Nat.cast_le.mp (ha.trans
    ((mul_le_mul_of_nonneg_right hc' hx'.le).trans (by linarith)))
  refine ⟨shiftSmall a H,?_,?_⟩
  · intro i j he
    unfold shiftSmall at he
    split_ifs at he <;> omega
  rw [sum_add_distrib]
  have hv := sum_le_sum (s := Ico N (2*N)) (fun i _ ↦ shift_bound hc ha hH h₀ (halfPair i))
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*N-N=N by omega] at hv
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*N-N=N by omega,mul_one]
  refine (add_le_add hv le_rfl).trans (shifted_total (by positivity) hx' hc hc' hC'
    (Nat.lt_floor_add_one _).le hs hH' (by positivity) ?_ ?_)
  · exact (hN a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hx').mpr ha) 2) (by positivity))
  · exact (div_le_iff₀ (by positivity)).mp hu

end RokickiConstant.GapCarry
