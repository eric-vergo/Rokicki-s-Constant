/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceCorrelationTargets

/-! # Orthogonality at a shifted complete period by finite Möbius inversion -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

private theorem mobius_iff (f g : ℕ → ℝ) :
    (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
    ∀ n > 0, ∑ d ∈ n.divisors, (μ (n/d) : ℝ) * g d = f n := by
  rw [sum_eq_iff_sum_mul_moebius_eq]
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (μ x : ℝ) * g y)]

theorem sum_ramanujan {r : ℕ} (hr : 0 < r) (h : ℕ) :
    ∑ t ∈ r.divisors, ramanujan t h = if r ∣ h then (r : ℝ) else 0 := by
  refine (mobius_iff (fun t ↦ ramanujan t h) (fun n ↦ if n ∣ h then (n : ℝ) else 0)).mpr
    ?_ r hr
  intro n _
  unfold ramanujan
  apply sum_congr rfl
  intro d _
  simp [mul_comm]

private theorem crt_gcd (d e h : ℕ) (hd : 0 < d) (he : 0 < e) :
    (d : ℝ) * e * crtDensity d e h =
      if d.gcd e ∣ h then (d.gcd e : ℝ) else 0 := by
  have hne : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hd.ne' he.ne'
  rw [crtDensity, ← Nat.cast_mul, ← Nat.gcd_mul_lcm d e, Nat.cast_mul]
  split <;> simp [hne]

private theorem crt_inner (d s h : ℕ) (hd : 0 < d) (hs : 0 < s) :
    ∑ e ∈ s.divisors, (μ (s/e) : ℝ) * ((d : ℝ) * e * crtDensity d e h) =
      if s ∣ d then ramanujan s h else 0 := by
  refine (mobius_iff (fun t ↦ if t ∣ d then ramanujan t h else 0)
    (fun e ↦ (d : ℝ) * e * crtDensity d e h)).mp ?_ s hs
  intro e he
  have hg := Nat.gcd_pos_of_pos_left e hd
  rw [crt_gcd d e h hd he, ← sum_ramanujan hg, ← sum_filter]
  congr 1
  ext t
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, he.ne', hg.ne', and_comm]

theorem crt_orthogonality (r s h : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∑ d ∈ r.divisors, ((d : ℝ) * μ (r/d)) *
      ∑ e ∈ s.divisors, (e : ℝ) * μ (s/e) * crtDensity d e h =
        if s = r then ramanujan s h else 0 := by
  have hi : ∑ d ∈ r.divisors, (μ (r/d) : ℝ) *
      (if s ∣ d then ramanujan s h else 0) = if s = r then ramanujan s h else 0 := by
    refine (mobius_iff (fun n ↦ if s = n then ramanujan s h else 0)
      (fun d ↦ if s ∣ d then ramanujan s h else 0)).mp ?_ r hr
    intro n hn
    simp [sum_ite_eq, Nat.mem_divisors, hn.ne']
  rw [← hi]
  apply sum_congr rfl
  intro d hd
  rw [← crt_inner d s h (Nat.pos_of_mem_divisors hd) hs, mul_sum, mul_sum]
  apply sum_congr rfl
  intro e _
  ring

theorem divisorAverage_crt (R B h : ℕ) :
    divisorAverage R B (fun d ↦ divisorAverage R B (fun e ↦ crtDensity d e h)) =
      ramanujanMain R B h := by
  unfold divisorAverage ramanujanMain
  apply sum_congr rfl
  intro r hr
  have hr' : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  simp only [mul_sum]
  rw [sum_comm (s := r.divisors)]
  rw [sum_eq_single_of_mem r hr]
  · have he := crt_orthogonality r r h hr' hr'
    simp only [↓reduceIte] at he
    rw [← he]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    ring
  · intro s hs hne
    have he := crt_orthogonality r s h hr' (mem_Icc.mp (mem_filter.mp hs).1).1
    rw [ite_eq_right hne] at he
    simp_rw [mul_sum] at he
    rw [← mul_zero ((μ r : ℝ) / r.totient * ((μ s : ℝ) / s.totient)), ← he]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    ring

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.divisorAverage_crt
