/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSignaturePhase
import research.GapMeanScale
import research.GapSmallTail

/-! # A strict saving in the cost of coding past signatures under rationality -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Rotate the first H ranks so that the first a go to the back. -/
private def rotateRank (a H j : ℕ) :=
  if j < a then H-a+j else if j < H then j-a else j

private theorem rotate_injective {a H : ℕ} (ha : a ≤ H) :
    Function.Injective (rotateRank a H) := by
  intro i j he
  unfold rotateRank at he
  split_ifs at he <;> omega

open Classical in
private theorem rotate_cost {x c : ℝ} (hc : 0 < c)
    {a H : ℕ} (ha : (a:ℝ) ≤ c*x) (hH : 2*x ≤ H) (h₀ : a ≤ H) (i : ℕ) :
    (rotateRank a H (⌊gapTail i⌋₊/2) : ℝ) ≤
      (1/2+c/4)*gapTail i - a + (if gapTail i ≤ 2*a then (H:ℝ) else 0) := by
  let j := ⌊gapTail i⌋₊/2
  have hy := gapTail_positive i
  have hj : 2*(j:ℝ) ≤ gapTail i :=
    (show 2*(j:ℝ) ≤ ⌊gapTail i⌋₊ by exact_mod_cast Nat.mul_div_le ⌊gapTail i⌋₊ 2).trans
      (Nat.floor_le hy.le)
  change (rotateRank a H j : ℝ) ≤ _
  have he : (0:ℝ) ≤ if gapTail i ≤ 2*a then (H:ℝ) else 0 := by split <;> positivity
  unfold rotateRank
  split
  · rename_i h
    have hm : gapTail i ≤ 2*a := (Nat.lt_floor_add_one _).le.trans
      (by exact_mod_cast (show ⌊gapTail i⌋₊ + 1 ≤ 2*a by unfold j at h; omega))
    rw [ite_eq_left hm,Nat.cast_add,Nat.cast_sub h₀]
    nlinarith
  · rename_i h
    split
    · rw [Nat.cast_sub (not_lt.mp h)]
      nlinarith
    · rename_i h'
      have hh : 2*x ≤ j := hH.trans (Nat.cast_le.mpr (not_lt.mp h'))
      nlinarith only [hj,he,ha,mul_le_mul_of_nonneg_left
        (show 4*x ≤ gapTail i by linarith) hc.le]

private theorem rank_gain {n x c C a H B U : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 128*C*c ≤ 1) (hx' : 8 ≤ c*x)
    (ha : c*x ≤ a+1) (hH : H ≤ 4*x) (hb : 0 ≤ B)
    (hb' : B ≤ C*n*(2*c)^2) (hu : U ≤ (1+c/8)*(n*x)) :
    (1/2+c/4)*U - n*a + B*H ≤ (1/2-c/4)*(n*x) := by
  have ht : B*H ≤ c/8*(n*x) := by
    refine (mul_le_mul_of_nonneg_left hH hb).trans
      ((mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 4*x)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ c*x*n by positivity)]
  have hq : (1/2+c/4)*U ≤ (1/2+3*c/8)*(n*x) := by
    refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/2+c/4 by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [ht,hq,mul_le_mul_of_nonneg_left (show 7*(c*x)/8 ≤ a by linarith) hn.le,
    show 0 ≤ c*x*n by positivity]

theorem pastRankGapAt_of_label {T : ℕ → ℕ} (hT : pastLabelLawAt T) : pastRankGapAt T := by
  classical
  obtain ⟨C,hC,hs⟩ := smallTailLaw_proof
  let c := 1/(128*C+1)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hC' : 128*C*c ≤ 1 := by
    unfold c
    rw [mul_one_div,div_le_one (by positivity)]
    linarith
  refine ⟨c/4,by positivity,?_⟩
  intro hq
  have hm := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs,hT hq,hm.eventually_le_const (show 1 < 1+c/8 by linarith),
    (hl.const_mul_atTop hc).eventually_ge_atTop 8,hl.eventually_ge_atTop 2,eventually_gt_atTop 1]
    with N hs' hp hu h₀ hx' hn L hL
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  change 2 ≤ log N at hx'
  let a := ⌊c*log N⌋₊
  let H := 4*⌊log N⌋₊
  have ha : (a:ℝ) ≤ c*log N := Nat.floor_le (by positivity)
  have hH : 2*log N ≤ H := by
    unfold H
    push_cast
    linarith [Nat.lt_floor_add_one (log N)]
  have h₁ : a ≤ H := Nat.cast_le.mp (ha.trans
    ((mul_le_mul_of_nonneg_right hc' hx.le).trans (by linarith)))
  refine ⟨fun i ↦ rotateRank a H (⌊gapTail i⌋₊/2),?_,?_⟩
  · intro i hi j hj hm he
    exact hp L hL i (mem_Ico.mp hi).1 j (mem_Ico.mp hj).1 hm (rotate_injective h₁ he)
  have hh := hs' 0 (Nat.zero_le _) (2*a) (by positivity)
  simp only [Nat.add_zero] at hh
  have he := sum_le_sum (s := Ico N (2*N)) (fun i _ ↦ rotate_cost hc ha hH h₁ i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*N-N=N by omega] at he
  refine he.trans (rank_gain (by positivity) hx hc hc' hC' h₀ (Nat.lt_floor_add_one _).le
    ?_ (by positivity) ?_ ?_)
  · unfold H
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num)
  · exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hx).mpr (by linarith)) _) (by positivity))
  · rw [show ∑ i ∈ Ico N (2*N), gapTail i = primeTail (2*N) - primeTail N by
      simpa using sum_terminal N 0]
    simpa using (div_le_iff₀ (show 0 < (N:ℝ)*log N by positivity)).mp hu

theorem pastRankGap_proof : pastRankGap := pastRankGapAt_of_label pastLabelLaw_proof

theorem pastRankCriterion_proof : pastRankCriterion := by
  intro h
  by_contra hq
  obtain ⟨η,hη,hp⟩ := pastRankGap_proof
  obtain ⟨N,⟨L,hL,ha⟩,hb,hn⟩ :=
    ((h (η/2) (by positivity)).and_eventually ((hp hq).and (eventually_gt_atTop 1))).exists
  obtain ⟨f,hf,hu⟩ := hb L hL
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  exact (not_lt_of_ge ((ha f hf).trans hu))
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end RokickiConstant.GapCarry
