/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTestTargets
import research.PrimeLagAnchor
import research.PrimeLagDivisors
import research.DivisorBudget

/-! # Two actual shifted tests at a prime anchor -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

theorem sf_subset {R : ℕ} : squarefreeRange R ⊆ testModuli R 1 := by
  intro m hm
  obtain ⟨hp,hu,_⟩ := sf_mem hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,Nat.coprime_one_right _⟩

theorem beta_eq {r d : ℕ} (hr : Squarefree r) (hd : d ∣ r) :
    beta r d = ((μ r:ℝ) / r.totient) * ((d:ℝ) * μ (r/d)) := by
  have he := Nat.mul_div_cancel' hd
  obtain ⟨hc,_,hs⟩ := Nat.squarefree_mul_iff.mp (he.symm ▸ hr : Squarefree (d * (r/d)))
  have hμ : (μ r:ℝ) = (μ d:ℝ) * μ (r/d) := by
    rw [← Int.cast_mul,← isMultiplicative_moebius.2 hc,he]
  unfold beta
  rw [hμ,show ((μ d:ℝ) * μ (r/d) / r.totient) * ((d:ℝ) * μ (r/d)) =
    (μ d:ℝ) * d / r.totient * ((μ (r/d):ℝ)^2) by ring,
    ← Int.cast_pow,moebius_sq_eq_one_of_squarefree hs,Int.cast_one,mul_one]

private noncomputable def pulse (Y Z i d : ℕ) : ℝ :=
  if i ∈ Ico Y Z ∧ d ∣ i then 1 else 0

theorem test_expansion (R Y Z i : ℕ) (c : ℝ) :
    divisorTest R 1 Y Z c i =
      c * ∑ r ∈ squarefreeRange R, ∑ d ∈ r.divisors, beta r d * pulse Y Z i d := by
  unfold divisorTest
  by_cases hi : i ∈ Ico Y Z
  · rw [if_pos hi]
    congr 1
    refine (sum_subset (sf_subset (R:=R)) (f := fun r ↦
      ((μ r:ℝ)/r.totient) * ramanujan r i) ?_).symm.trans ?_
    · intro r hr hn
      have hs : ¬ Squarefree r := fun h ↦ hn (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,(mem_Icc.mp (mem_filter.mp hr).1).2⟩,h⟩)
      simp [moebius_eq_zero_of_not_squarefree hs]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [ramanujan,mul_sum]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [beta_eq (sf_mem hr).2.2 (Nat.dvd_of_mem_divisors hd)]
    by_cases h : d ∣ i <;> simp [h,pulse,hi]
  simp [pulse,hi]

theorem test_product (R Y Z a b : ℕ) (right : Bool) (c : ℝ) :
    (∑ p ∈ intervalPrimes Y Z, divisorTest R 1 Y Z c (offset right p a) *
        divisorTest R 1 Y Z c (offset right p b)) =
      c^2 * twoTests R (fun d e ↦ jointCount Y Z a b d e right) := by
  have hp (p d e : ℕ) :
      pulse Y Z (offset right p a) d * pulse Y Z (offset right p b) e =
      if offset right p a ∈ Ico Y Z ∧ offset right p b ∈ Ico Y Z ∧
        d ∣ offset right p a ∧ e ∣ offset right p b then (1:ℝ) else 0 := by
    unfold pulse
    split_ifs <;> first | tauto | norm_num
  have he (p : ℕ) :
      divisorTest R 1 Y Z c (offset right p a) * divisorTest R 1 Y Z c (offset right p b) =
      c^2 * twoTests R (fun d e ↦
        pulse Y Z (offset right p a) d * pulse Y Z (offset right p b) e) := by
    rw [test_expansion,test_expansion,mul_mul_mul_comm,← sq,sum_mul_sum,twoTests]
    congr 1
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [sum_mul_sum]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ mul_mul_mul_comm ..
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  unfold twoTests
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  simp_rw [← mul_sum,hp,sum_boole,jointCount]

theorem main_product (R a b : ℕ) :
    mainPair R a b = twoTests R (jointDensity a b (Nat.dist a b)) := by
  unfold mainPair twoTests
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  unfold unitProduct
  simp_rw [sum_div]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ ?_
  unfold beta
  ring

theorem two_sub (R : ℕ) (f g : ℕ → ℕ → ℝ) (N : ℝ) :
    twoTests R f - N * twoTests R g = twoTests R (fun d e ↦ f d e - N * g d e) := by
  unfold twoTests
  simp_rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ by ring

end RokickiConstant.MarkedMoments.Lag
