/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWheelLimitTargets
import research.PrimeTupleHarmonic

/-! # Choosing a fixed wheel and counting bounded-span patterns -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem small_wheel {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℕ, 0 < P ∧ (P.totient:ℝ) ≤ δ*P := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (1/δ))
  let M := n.factorial
  have hm : 0 < M := Nat.factorial_pos _
  have ha : 1/δ < (harmonic n:ℝ) := by
    refine lt_of_lt_of_le ((lt_log_iff_exp_lt (by positivity : 0 < (n:ℝ)+1)).mpr
      (by linarith)) (by simpa using log_add_one_le_harmonic n)
  have hb : (δ*M) * (harmonic n:ℝ) ≤ M := by
    let S := (range n).image (·+1)
    have hs : S ⊆ M.divisors := by
      intro d he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) (mem_range.mp hi),hm.ne'⟩
    have ht : ∑ d ∈ M.divisors, ((M/d).totient:ℝ) = M := by
      rw [← Nat.cast_sum,Nat.sum_div_divisors,Nat.sum_totient]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (f := fun d ↦ ((M/d).totient:ℝ)) (fun _ _ _ ↦ by positivity)).trans_eq ht)
    unfold S
    rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he),harmonic]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hd' : i+1 ∣ M := Nat.dvd_factorial (by omega) (mem_range.mp hi)
    have hi' : 0 < M/(i+1) := Nat.div_pos (Nat.le_of_dvd hm hd') (by omega)
    refine le_trans (le_of_eq ?_) (h _ hi').le
    rw [Nat.cast_div hd' (by positivity : ((i+1:ℕ):ℝ) ≠ 0),Nat.cast_add,Nat.cast_one]
    ring
  have hv := (div_lt_iff₀ hd).mp ha
  linarith only [hb,mul_lt_mul_of_pos_right hv (Nat.cast_pos.mpr hm : (0:ℝ)<M)]

theorem choose_power (m h : ℕ) : (m.choose h : ℝ) ≤ (exp 1 / h * m)^h := by
  rcases le_or_gt h m with hh|hh
  · exact (single_le_sum (f := fun i ↦ (m.choose i:ℝ)) (fun _ _ ↦ by positivity)
      (mem_range.mpr (Nat.lt_succ_self h))).trans (Real.sum_choose_le_exp_pow hh)
  · rw [Nat.choose_eq_zero_of_lt hh,Nat.cast_zero]
    positivity

end RokickiConstant.GapCarry
