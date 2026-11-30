/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat

/-! # Quadratic-error bounds for ordinary convergents in lowest terms -/

open Real GenContFract

namespace RokickiConstant.ThirdGrid

private theorem integral_continuants (x : ℝ) (n : ℕ) :
    ∃ a b : ℤ, ((GenContFract.of x).contsAux n).a = a ∧ ((GenContFract.of x).contsAux n).b = b := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp [contsAux], by simp [contsAux]⟩
  | one => exact ⟨⌊x⌋, 1, by simp [contsAux], by simp [contsAux]⟩
  | more n hp hc =>
    obtain ⟨u, v, hu, hv⟩ := hp
    obtain ⟨a, b, ha, hb⟩ := hc
    cases hg : (GenContFract.of x).s.get? n with
    | none => exact ⟨a, b, by simpa [contsAux, hg] using ha, by simpa [contsAux, hg] using hb⟩
    | some g =>
      obtain ⟨h1, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hg
      exact ⟨z * a + u, z * b + v,
        by simp [contsAux, hg, nextConts, nextNum, h1, hz, ha, hu],
        by simp [contsAux, hg, nextConts, nextDen, h1, hz, hb, hv]⟩

/-- A convergent of an irrational real satisfies the quadratic error bound using
its denominator in lowest terms. -/
theorem abs_sub_convergent_le {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - x.convergent n| ≤ 1 / ((x.convergent n).den : ℝ) ^ 2 := by
  have hnt (j : ℕ) : ¬(GenContFract.of x).TerminatedAt j := fun hj ↦ by
    obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨j, hj⟩
    exact hx ⟨r, hr.symm⟩
  obtain ⟨a, b, ha, hb⟩ := integral_continuants x (n + 1)
  change (GenContFract.of x).nums n = a at ha
  change (GenContFract.of x).dens n = b at hb
  have hb1 : (1 : ℝ) ≤ (GenContFract.of x).dens n := by
    have hm := (monotone_nat_of_le_succ (fun j ↦ of_den_mono (v := x) (n := j))) (Nat.zero_le n)
    simpa using hm
  have hbpos : 0 < b := by exact_mod_cast (show (0 : ℝ) < b by linarith)
  have hrat : x.convergent n = Rat.divInt a b := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, conv_eq_num_div_den, ha, hb, Rat.cast_divInt]
  have hd : ((x.convergent n).den : ℝ) ≤ (GenContFract.of x).dens n := by
    rw [hrat, hb]
    exact_mod_cast Int.le_of_dvd hbpos (Rat.den_dvd a b)
  rw [← Real.convs_eq_convergent]
  refine (abs_sub_convs_le (hnt n)).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [sq]
  exact mul_le_mul hd (hd.trans of_den_mono) (by positivity) (zero_le_one.trans hb1)

end RokickiConstant.ThirdGrid
