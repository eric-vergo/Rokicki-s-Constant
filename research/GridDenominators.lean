/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FixedGridPrimeClusters

/-! # Odd parts of denominators of good rational approximations -/

open Real Filter Topology

namespace RokickiConstant.ThirdGrid

/-- A fixed dyadic grid eventually misses every approximation of exponent greater than one. -/
theorem eventually_grid_error_gt {x : ℝ} {q : ℕ} (hq : 0 < q)
    (h : Tendsto (fun N : ℕ ↦ |x - round (q * 2 ^ N * x) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℤ, ((q : ℝ) * 2 ^ N) ^ (-(1 + ε)) <
      |x - a / ((q : ℝ) * 2 ^ N)| := by
  have hhalf : (1 / 2 : ℝ) ^ (1 + ε) < 1 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1) (show 1 < 1 + ε by linarith)
  filter_upwards [h (lt_mem_nhds hhalf),
    eventually_ge_atTop 1] with N herr hN a
  let D := (q : ℝ) * 2 ^ N
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : (2 : ℝ) ^ N ≤ D := by
    dsimp [D]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  change (1 / 2 : ℝ) ^ (1 + ε) < |x - round (D * x) / D| ^ ((N : ℝ)⁻¹) at herr
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) _) herr hn
  rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hn.ne', Real.rpow_one] at hpow
  have hrewrite : ((1 / 2 : ℝ) ^ (1 + ε)) ^ (N : ℝ) = ((2 : ℝ) ^ N) ^ (-(1 + ε)) := by
    rw [one_div, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm]
  rw [hrewrite] at hpow
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hD' (by linarith)).trans_lt
    (hpow.trans_le ?_)
  change |x - round (D * x) / D| ≤ |x - a / D|
  have he (a : ℤ) : x - a / D = (D * x - a) / D := by field_simp
  rw [he, he, abs_div, abs_div]
  exact div_le_div_of_nonneg_right (round_le _ _) (abs_nonneg _)

/-- Bounded odd parts bound the denominator of every approximation of exponent greater
than one. The bound may depend on the real, the exponent and the odd-part cutoff. -/
theorem exists_den_bound_of_oddPart_le {x : ℝ}
    (h : ∀ q : ℕ, 0 < q → Tendsto (fun N : ℕ ↦ |x - round (q * 2 ^ N * x) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ D : ℕ, ∀ r : ℚ, ordCompl[2] r.den ≤ B →
      |x - r| ≤ (r.den : ℝ) ^ (-(1 + ε)) → r.den ≤ D := by
  have hgrid := (eventually_all_finset (Finset.Icc 1 B)).2 fun q hq ↦
    eventually_grid_error_gt (Finset.mem_Icc.mp hq).1 (h q (Finset.mem_Icc.mp hq).1) hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 hgrid
  refine ⟨B * 2 ^ M, ?_⟩
  intro r hB he
  let q := ordCompl[2] r.den
  let N := r.den.factorization 2
  have hq : 0 < q := Nat.ordCompl_pos 2 r.den_ne_zero
  have hd : q * 2 ^ N = r.den := (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self ..)
  have hd' : (q : ℝ) * 2 ^ N = r.den := by exact_mod_cast hd
  by_cases hn : N ≤ M
  · rw [← hd]
    exact Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) hn)
  · have hbad := hM N (by omega) q (Finset.mem_Icc.mpr ⟨hq, hB⟩) r.num
    rw [hd', ← Rat.cast_def] at hbad
    exact (not_lt_of_ge he hbad).elim

/-- Only finitely many reduced rationals satisfy a superlinear approximation
bound and a fixed bound on the odd part of the denominator. -/
theorem finite_good_oddPart_le {x : ℝ}
    (h : ∀ q : ℕ, 0 < q → Tendsto (fun N : ℕ ↦ |x - round (q * 2 ^ N * x) /
      (q * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    {r : ℚ | ordCompl[2] r.den ≤ B ∧ |x - r| ≤ (r.den : ℝ) ^ (-(1 + ε))}.Finite := by
  obtain ⟨D, hD⟩ := exists_den_bound_of_oddPart_le h hε B
  let A : ℤ := ⌈(|x| + 1) * D⌉
  have hf := ((Set.finite_Icc (-A) A).prod (Set.finite_Iic D)).image
    (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / p.2)
  apply hf.subset
  intro r ⟨hb, he⟩
  have hd := hD r hb he
  have hden : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hdist := he.trans (Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith))
  have habs : |(r : ℝ)| ≤ |x| + 1 := by
    calc
      |(r : ℝ)| = |x - (x - r)| := by ring_nf
      _ ≤ |x| + |x - r| := abs_sub _ _
      _ ≤ _ := by linarith
  have heq : (r.num : ℝ) = r * r.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have hn : |r.num| ≤ A := by
    exact_mod_cast (show |(r.num : ℝ)| ≤ (A : ℝ) from calc
      _ = |(r : ℝ)| * r.den := by rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den)]
      _ ≤ (|x| + 1) * D := mul_le_mul habs (by exact_mod_cast hd) (by positivity) (by positivity)
      _ ≤ _ := Int.le_ceil _)
  exact ⟨(r.num, r.den), ⟨abs_le.mp hn, hd⟩, Rat.num_div_den _⟩

/-- Along any injective sequence of good rational approximations to the original
constant the odd parts of reduced denominators tend to infinity. -/
theorem tendsto_oddPart_of_good_approximations (h : ∀ r, 0 < r → ClusterSize r)
    {ε : ℝ} (hε : 0 < ε) {u : ℕ → ℚ} (hu : Function.Injective u)
    (he : ∀ᶠ n in atTop, |rokickiConstant - u n| ≤ ((u n).den : ℝ) ^ (-(1 + ε))) :
    Tendsto (fun n ↦ ordCompl[2] (u n).den) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hf := finite_good_oddPart_le (fun _ hq ↦ grid_rate_of_shortIntervalClusters h hq) hε B
  have hu' : Tendsto u atTop cofinite := Nat.cofinite_eq_atTop ▸ hu.tendsto_cofinite
  filter_upwards [hu' hf.compl_mem_cofinite, he] with n hn hn'
  by_contra! hbad
  exact hn ⟨hbad.le, hn'⟩

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.tendsto_oddPart_of_good_approximations
