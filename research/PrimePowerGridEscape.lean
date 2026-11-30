/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseGridEscapeTargets
import research.ConvergentError

/-! # Convergent denominator escape in prime-power bases -/

open Filter Real Topology

namespace RokickiConstant.Stammer

private theorem finite_quadratic_of_bounded_primeToPart {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hgrid : baseGridQuadraticLaw (p^h)) (B : ℕ) :
    {r : ℚ | ordCompl[p] r.den ≤ B ∧
      |rokickiConstantBase (p^h) - r| ≤ 1 / (r.den : ℝ)^2}.Finite := by
  have hgrids := (eventually_all_finset (Finset.Icc 1 (B*p^h))).2 fun q hq ↦
    hgrid q (Finset.mem_Icc.mp hq).1 1 one_pos
  obtain ⟨M, hM⟩ := eventually_atTop.1 hgrids
  let D := B*p^h*(p^h)^M
  let x := rokickiConstantBase (p^h)
  let A : ℤ := ⌈(|x|+1)*D⌉
  apply (((Set.finite_Icc (-A) A).prod (Set.finite_Iic D)).image
    (fun z : ℤ × ℕ ↦ (z.1 : ℚ)/z.2)).subset
  intro r ⟨hB, he⟩
  let e := r.den.factorization p
  let n := e / h
  let q := ordCompl[p] r.den * p^(e%h)
  have hq : 0 < q := Nat.mul_pos (Nat.ordCompl_pos _ r.den_ne_zero) (pow_pos hp.pos _)
  have hqB : q ≤ B*p^h :=
    Nat.mul_le_mul hB (Nat.pow_le_pow_right hp.pos (Nat.mod_lt e hh).le)
  have hd : q*(p^h)^n = r.den := by
    calc
      _ = ordCompl[p] r.den * p^(e%h+h*(e/h)) := by
        dsimp only [q,n]
        rw [← pow_mul, mul_assoc, ← pow_add]
      _ = r.den := by
        rw [Nat.mod_add_div e h, mul_comm]
        exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hd' : (q:ℝ)*((p^h:ℕ):ℝ)^n = r.den := by exact_mod_cast hd
  have hn : n ≤ M := by
    by_contra! hn
    have hh := hM n hn.le q (Finset.mem_Icc.mpr ⟨hq,hqB⟩) r.num
    rw [hd', ← Rat.cast_def] at hh
    exact hh.not_ge he
  have hD : r.den ≤ D :=
    hd ▸ Nat.mul_le_mul hqB (Nat.pow_le_pow_right (pow_pos hp.pos _) hn)
  have hr : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsmall : |x-r| ≤ 1 := he.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hr))
  have habs : |(r:ℝ)| ≤ |x|+1 := by
    calc
      |(r:ℝ)| = |x-(x-r)| := by ring_nf
      _ ≤ _ := by linarith [abs_sub x (x-r)]
  have heq : (r.num:ℝ) = r*r.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have hnum : |r.num| ≤ A := by
    exact_mod_cast (show |(r.num:ℝ)| ≤ (A:ℝ) from calc
      _ = |(r:ℝ)| * r.den := by
        rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.den : (0:ℝ) ≤ r.den)]
      _ ≤ (|x|+1)*D :=
        mul_le_mul habs (by exact_mod_cast hD) (by positivity) (by positivity)
      _ ≤ _ := Int.le_ceil _)
  exact ⟨(r.num,r.den), ⟨abs_le.mp hnum,hD⟩, Rat.num_div_den _⟩

/-- A bound on the prime-to-p part would put a convergent on one of finitely many
multiples of a base-p^h grid, since the p-adic exponent has only h possible remainders. -/
theorem primePowerConvergentEscape_of_grid {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hgrid : baseGridQuadraticLaw (p^h)) : primePowerConvergentEscape p h := by
  apply tendsto_atTop.2
  intro B
  let x := rokickiConstantBase (p^h)
  have hx : Irrational x := irrational_rokickiConstantBase
    (hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ h from hh)))
  have hf := finite_quadratic_of_bounded_primeToPart hp hh hgrid B
  have hc : Tendsto (fun n ↦ (x.convergent n:ℝ)) atTop (𝓝 x) := by
    simpa only [← Real.convs_eq_convergent] using GenContFract.of_convergence (v := x)
  have havoid := (hf.eventually_all (p := fun r n ↦ x.convergent n ≠ r)).2
    (fun r _ ↦ (hc.eventually_ne (hx ∘ fun he ↦ ⟨r,he.symm⟩)).mono
      (fun _ hn he ↦ hn (congrArg ((↑) : ℚ → ℝ) he)))
  filter_upwards [havoid] with n hn
  by_contra! hbad
  exact hn _ ⟨hbad.le,ThirdGrid.abs_sub_convergent_le hx n⟩ rfl

/-- The least exponent of a power of six divisible by a power of two is the
exponent of that power of two. -/
theorem two_pow_dvd_six_pow_iff (k n : ℕ) : 2^k ∣ 6^n ↔ k ≤ n := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by positivity), Nat.factorization_pow]
  simp [show (Nat.factorization 6) 2 = 1 by decide +kernel]

/-- At that least exponent, the base-six grid denominator divided by the square
of the original power-of-two denominator grows without bound. -/
theorem six_pow_div_four_pow_tendsto_atTop :
    Tendsto (fun k : ℕ ↦ (6:ℝ)^k / (4:ℝ)^k) atTop atTop := by
  simpa only [← div_pow] using
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 6/4)

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.primePowerConvergentEscape_of_grid
#print axioms RokickiConstant.Stammer.two_pow_dvd_six_pow_iff
