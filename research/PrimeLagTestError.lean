/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTwoTest
import research.PrimeLagOscillation

/-! # Loss from the ordinary progression errors in two shifted prime tests -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

theorem sf_down {m d R : ℕ} (hm : m ∈ squarefreeRange R) (hd : d ∣ m) :
    d ∈ squarefreeRange R := by
  obtain ⟨hp,hu,hs⟩ := sf_mem hm
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
    (Nat.le_of_dvd hp hd).trans hu⟩,squarefree_dvd hs hd⟩

private theorem single_budget (R : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ r ∈ squarefreeRange R, ∑ d ∈ r.divisors, |beta r d| * f d ≤
      ramanujanMain R 1 0 ^ 2 * ∑ d ∈ squarefreeRange R, f d := by
  let E (d : ℕ) := if d ∈ squarefreeRange R then f d else 0
  have hE (d) : 0 ≤ E d := by unfold E; split; apply hf; exact le_rfl
  have he : ∑ d ∈ testModuli R 1, E d = ∑ d ∈ squarefreeRange R, f d := by
    simp only [E,← sum_filter]
    congr 1
    ext d
    exact ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨sf_subset h,h⟩⟩
  rw [← he]
  refine le_trans ?_ (divisorBudgetLaw_proof R 1 E hE)
  unfold divisorBudget
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sf_subset fun r _ _ ↦
    mul_nonneg (abs_nonneg _) (sum_nonneg fun d _ ↦ mul_nonneg (abs_nonneg _) (hE d)))
  apply le_of_eq
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [beta_eq (sf_mem hr).2.2 (Nat.dvd_of_mem_divisors hd),abs_mul,mul_assoc]
  simp [E,sf_down hr (Nat.dvd_of_mem_divisors hd)]

theorem double_budget (R : ℕ) (f : ℕ → ℕ → ℝ) :
    |twoTests R f| ≤ ramanujanMain R 1 0 ^ 4 *
      ∑ d ∈ squarefreeRange R, ∑ e ∈ squarefreeRange R, |f d e| := by
  let G (d : ℕ) := ∑ s ∈ squarefreeRange R, ∑ e ∈ s.divisors, |beta s e| * |f d e|
  have hG (d) : 0 ≤ G d :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine le_trans ?_ ((single_budget R G hG).trans ?_)
  · unfold twoTests
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ ↦ ?_)
    rw [sum_comm]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ ↦ ?_)
    unfold G
    rw [mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ ↦ ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul,abs_mul,mul_assoc]
  · rw [show 4 = 2+2 from rfl,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_sum]
    exact sum_le_sum fun d _ ↦ single_budget R _ (fun e ↦ abs_nonneg _)

theorem twoTestErrorLaw_proof : twoTestErrorLaw := by
  intro R H Q Y Z hr hy hh E he hv a b ha hb right c
  rw [test_product,main_product,mul_assoc (c^2),← mul_sub,two_sub,abs_mul,abs_of_nonneg (sq_nonneg c),
    mul_assoc (c^2)]
  refine mul_le_mul_of_nonneg_left ((double_budget ..).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (sq_nonneg _)
  refine le_trans (b := ∑ d ∈ squarefreeRange R, ∑ e ∈ squarefreeRange R,
    (E (d.lcm e) + 2*(H:ℝ))) ?_ ?_
  · refine sum_le_sum fun d hd ↦ sum_le_sum fun e h ↦ ?_
    obtain ⟨hd,hu,hs⟩ := sf_mem hd
    obtain ⟨h,hw,ht⟩ := sf_mem h
    have hq : d.lcm e ≤ Q := by
      rw [sq] at hr
      exact (Nat.le_of_dvd (Nat.mul_pos hd h) (Nat.lcm_dvd (dvd_mul_right d e)
        (dvd_mul_left e d))).trans ((Nat.mul_le_mul hu hw).trans hr)
    have hsf := squarefree_lcm hs ht
    exact jointCountLaw_proof _ _ _ _ _ _ _ _ _ hd h (hq.trans_lt hy) hh ha hb (he _)
      (hv _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hsf.ne_zero.bot_lt,hq⟩,hsf⟩))
  · simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    refine add_le_add (pairCostLaw_proof _ _ hr E he) ?_
    have hcard : (squarefreeRange R).card ≤ R :=
      (card_le_card (filter_subset _ _)).trans_eq (by simp)
    rw [← mul_assoc,← sq,mul_comm]
    gcongr

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.twoTestErrorLaw_proof
