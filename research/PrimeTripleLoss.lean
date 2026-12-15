/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTripleTargets
import Mathlib.Analysis.PSeries

/-! # A bounded mean singular factor over the triangle of prime triples -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

private noncomputable def part (d : ℕ) := 1 / (d:ℝ)^(1/4:ℝ)
private noncomputable def seriesTerm (d : ℕ) := 1 / (d:ℝ)^(5/4:ℝ)
private noncomputable def series := ∑' d, seriesTerm d

private theorem sum_bound (s : Finset ℕ) : ∑ d ∈ s, seriesTerm d ≤ series := by
  have hs : Summable seriesTerm := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  exact hs.sum_le_tsum _ fun _ _ ↦ by unfold seriesTerm; positivity

private theorem square_bound (h : ℕ) :
    tripleLoss h ^ 2 ≤ series * ∑ d ∈ h.divisors, part d := by
  let f d := √(seriesTerm d)
  let g d := √(part d)
  have he : tripleLoss h = ∑ d ∈ h.divisors, f d * g d := by
    refine sum_congr rfl fun d hd ↦ ?_
    have hp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    unfold f g seriesTerm part
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul, ← Real.rpow_add hp,
      Real.sqrt_eq_rpow, one_div, one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul hp.le]
    norm_num
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h₁ (d) : f d ^ 2 = seriesTerm d := Real.sq_sqrt (by unfold seriesTerm; positivity)
  have h₂ (d) : g d ^ 2 = part d := Real.sq_sqrt (by unfold part; positivity)
  simp_rw [h₁, h₂]
  exact mul_le_mul_of_nonneg_right (sum_bound _) (sum_nonneg fun _ _ ↦ by unfold part; positivity)

private theorem part_mean (H : ℕ) :
    ∑ h ∈ Ioc 0 H, ∑ d ∈ h.divisors, part d ≤ H * series := by
  have he (h) (hh : h ∈ Ioc 0 H) : ∑ d ∈ h.divisors, part d =
      ∑ d ∈ Ioc 0 H, if h ≠ 0 ∧ d ∣ h then part d else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext d
    obtain ⟨hp,hb⟩ := mem_Ioc.mp hh
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
      (Nat.le_of_dvd hp h.1).trans hb⟩,h.2,h.1⟩, fun h ↦ ⟨h.2.2,h.2.1⟩⟩
  rw [sum_congr rfl he, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound (Ioc 0 H)) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hp : 0 < d := (mem_Ioc.mp hd).1
  have hset : (Ioc 0 H).filter (fun n ↦ n ≠ 0 ∧ d ∣ n) =
      (range (H+1)).filter (fun n ↦ n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← sum_filter, sum_const, nsmul_eq_mul, hset, Nat.card_multiples']
  have hb : ((H/d:ℕ):ℝ) * d ≤ H := by exact_mod_cast Nat.div_mul_le_self H d
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hb)
    (show 0 ≤ part d by unfold part; positivity)).trans_eq ?_
  unfold part seriesTerm
  rw [show (5/4:ℝ) = 1 + 1/4 by norm_num, Real.rpow_add (by positivity : 0 < (d:ℝ)),
    Real.rpow_one]
  ring

private theorem triple_square_mean (H : ℕ) :
    ∑ h ∈ Ioc 0 H, tripleLoss h ^ 2 ≤ series ^ 2 * H := by
  have hn : 0 ≤ series := by simpa using sum_bound ∅
  refine (sum_le_sum (fun h _ ↦ square_bound h)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (part_mean H) hn).trans_eq ?_
  ring

/-- A common second-moment constant for the divisor factor at every cutoff. -/
theorem tripleLoss_second :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∑ d ∈ Ioc 0 H, tripleLoss d ^ 2 ≤ C * H := by
  exact ⟨series^2+1, by positivity, fun H ↦ (triple_square_mean H).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))⟩

theorem tripleLossLaw_proof : tripleLossLaw := by
  refine ⟨series ^ 4 + series ^ 2 + 1, by positivity, fun H ↦ ?_⟩
  have hs (h : ℕ) : ∑ k ∈ Ioc h H, tripleLoss h * tripleLoss k * tripleLoss (k-h) ≤
      tripleLoss h ^ 2 * (series ^ 2 * H) + series ^ 2 * H := by
    have hd : ∑ k ∈ Ioc h H, tripleLoss (k-h) ^ 2 ≤ series ^ 2 * H := by
      refine le_trans ?_ (triple_square_mean H)
      have hi : Set.InjOn (fun k : ℕ ↦ k-h) (Ioc h H) := by
        intro a ha b hb
        have := mem_Ioc.mp ha
        have := mem_Ioc.mp hb
        dsimp
        omega
      rw [← sum_image hi (f := fun k ↦ tripleLoss k ^ 2)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
      rintro _ hk
      obtain ⟨k,hx,rfl⟩ := mem_image.mp hk
      have := mem_Ioc.mp hx
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hb : ∑ k ∈ Ioc h H, tripleLoss k ^ 2 ≤ series ^ 2 * H :=
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le h))
        (fun _ _ _ ↦ sq_nonneg _)).trans (triple_square_mean H)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hd)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    nlinarith [sq_nonneg (tripleLoss h * tripleLoss k - tripleLoss (k-h)),
      sq_nonneg (tripleLoss h * tripleLoss k + tripleLoss (k-h))]
  refine (sum_le_sum fun h _ ↦ hs h).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right (triple_square_mean H)
    (by positivity : 0 ≤ series ^ 2 * H)) _).trans ?_
  nlinarith [sq_nonneg (H:ℝ)]

end RokickiConstant.PrimeTupleSelberg
