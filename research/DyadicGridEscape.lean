/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeDeficitTargets
import research.FixedGridLoss
import research.ConvergentError

/-! # Quadratic-scale separation from a divergent dyadic prime deficit -/

open Filter Real Topology

namespace RokickiConstant.Stammer

/-- A divergent deficit makes the grid error exceed any fixed multiple of
the reciprocal squared grid denominator, uniformly over the integer numerator. -/
theorem eventually_grid_error_gt_quadratic_of_deficit
    (hdef : Tendsto (fun x : ℕ ↦ 2*(x.primeCounting : ℝ) - (2*x).primeCounting) atTop atTop)
    (hr : dyadicPrimeRunLaw) {q : ℕ} (hq : 0 < q) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, K / ((q : ℝ)*2^n)^2 <
      |rokickiConstant - a / ((q : ℝ)*2^n)| := by
  obtain ⟨M, hM⟩ := (eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop K))
  have hcut := (hdef.comp oddPrime_strictMono.tendsto_atTop).eventually_ge_atTop ((M : ℝ)+4)
  have hgrid := eventually_grid_bound_primeCounting hr hq
    (show 2*q < 2^(2*q) from Nat.lt_two_pow_self).le (by omega : 0 < 2*q)
  filter_upwards [hcut, hgrid] with n hn hbound a
  let c := (2*oddPrime n).primeCounting
  change (M : ℝ)+4 ≤ 2*((oddPrime n).primeCounting : ℝ) - (c : ℝ) at hn
  rw [primeCounting_oddPrime, Nat.cast_add, Nat.cast_ofNat] at hn
  have hle : M+c ≤ n+n := by exact_mod_cast (show (M : ℝ)+c ≤ n+n by linarith)
  have hpow : (2 : ℝ)^(M+c) ≤ (2 : ℝ)^(n+n) := pow_le_pow_right₀ (by norm_num) hle
  rw [pow_add, pow_add] at hpow
  have hpre : K * (2 : ℝ)^c < (2 : ℝ)^n * 2^n :=
    (mul_lt_mul_of_pos_right (hM M le_rfl) (by positivity)).trans_le hpow
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (2 : ℝ)^n ≤ (q : ℝ)*2^n := le_mul_of_one_le_left (by positivity) hq'
  calc
    K / ((q : ℝ)*2^n)^2 ≤ K / ((2 : ℝ)^n)^2 :=
      div_le_div_of_nonneg_left hK.le (by positivity) (pow_le_pow_left₀ (by positivity) hden 2)
    _ < 1 / (2 : ℝ)^c := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul, pow_two] using hpre
    _ ≤ _ := hbound a

private theorem finite_quadratic_of_bounded_oddPart
    (h : ∀ q : ℕ, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      1 / ((q : ℝ)*2^n)^2 < |rokickiConstant - a / ((q : ℝ)*2^n)|) (B : ℕ) :
    {r : ℚ | ordCompl[2] r.den ≤ B ∧ |rokickiConstant - r| ≤ 1 / (r.den : ℝ)^2}.Finite := by
  have hgrid := (eventually_all_finset (Finset.Icc 1 B)).2 fun q hq ↦
    h q (Finset.mem_Icc.mp hq).1
  obtain ⟨M, hM⟩ := eventually_atTop.1 hgrid
  let D := B*2^M
  let A : ℤ := ⌈(|rokickiConstant| + 1) * D⌉
  apply (((Set.finite_Icc (-A) A).prod (Set.finite_Iic D)).image
    (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / p.2)).subset
  intro r ⟨hb, he⟩
  let q := ordCompl[2] r.den
  let n := r.den.factorization 2
  have hq : 0 < q := Nat.ordCompl_pos 2 r.den_ne_zero
  have hd : q*2^n = r.den := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  have hd' : (q : ℝ)*2^n = r.den := by exact_mod_cast hd
  have hn : n ≤ M := by
    by_contra! hn
    have hbad := hM n hn.le q (Finset.mem_Icc.mpr ⟨hq, hb⟩) r.num
    rw [hd', ← Rat.cast_def] at hbad
    exact hbad.not_ge he
  have hD : r.den ≤ D := hd ▸ Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hn)
  have hr : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hsmall : |rokickiConstant - r| ≤ 1 :=
    he.trans (div_le_one (by positivity) |>.mpr (one_le_pow₀ hr))
  have habs : |(r : ℝ)| ≤ |rokickiConstant| + 1 := by
    calc
      |(r : ℝ)| = |rokickiConstant - (rokickiConstant - r)| := by ring_nf
      _ ≤ _ := by linarith [abs_sub rokickiConstant (rokickiConstant - r)]
  have heq : (r.num : ℝ) = r * r.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have hnum : |r.num| ≤ A := by
    exact_mod_cast (show |(r.num : ℝ)| ≤ (A : ℝ) from calc
      _ = |(r : ℝ)| * r.den := by
        rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den)]
      _ ≤ (|rokickiConstant| + 1) * D := mul_le_mul habs (by exact_mod_cast hD)
        (by positivity) (by positivity)
      _ ≤ _ := Int.le_ceil _)
  exact ⟨(r.num, r.den), ⟨abs_le.mp hnum, hD⟩, Rat.num_div_den _⟩

/-- The odd parts of the reduced convergent denominators escape every fixed bound. -/
theorem convergentOddPartEscape_of_deficit
    (hdef : Tendsto (fun x : ℕ ↦ 2*(x.primeCounting : ℝ) - (2*x).primeCounting) atTop atTop)
    (hr : dyadicPrimeRunLaw) : convergentOddPartEscape := by
  apply tendsto_atTop.2
  intro B
  have hf := finite_quadratic_of_bounded_oddPart (fun _ hq ↦
    eventually_grid_error_gt_quadratic_of_deficit hdef hr hq one_pos) B
  have hc : Tendsto (fun n ↦ (rokickiConstant.convergent n : ℝ)) atTop (𝓝 rokickiConstant) := by
    simpa only [← Real.convs_eq_convergent] using GenContFract.of_convergence (v := rokickiConstant)
  have havoid := (hf.eventually_all (p := fun r n ↦ rokickiConstant.convergent n ≠ r)).2
    (fun r _ ↦ (hc.eventually_ne (irrational_rokickiConstant' ∘ fun he ↦ ⟨r, he.symm⟩)).mono
      (fun _ hn he ↦ hn (congrArg ((↑) : ℚ → ℝ) he)))
  filter_upwards [havoid] with n hn
  by_contra! hbad
  exact hn _ ⟨hbad.le, ThirdGrid.abs_sub_convergent_le irrational_rokickiConstant' n⟩ rfl

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.eventually_grid_error_gt_quadratic_of_deficit
#print axioms RokickiConstant.Stammer.convergentOddPartEscape_of_deficit
