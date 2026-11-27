/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.RingTheory.PowerSeries.Trunc
import RokickiConstant.General.GeneratingSeries
import RokickiConstant.General.Lacunary

/-!
# Analytic continuation of the digit series across the unit circle

The digit series `digitSeries z = ∑ₖ bₖ z ^ (k + 1)` converges exactly on the open unit disk
(`RokickiConstant.summable_digitSeries_iff`). Outside the disk Mathlib's `tsum` is a totalized
value with no analytic meaning, so continuation is defined here only through agreement inside
the disk: `HasAnalyticContinuationAt F ζ` says that some function analytic at `ζ` agrees with
`F` at the points of a neighbourhood of `ζ` that lie in the open unit disk.

## Main results

* `RokickiConstant.tendsto_norm_digitSeries_nhdsLT_one`: along the reals, the digit series
  tends to infinity at `1`, because infinitely many digits equal one.
* `RokickiConstant.not_hasAnalyticContinuationAt_digitSeries_one`: the digit series has no
  analytic continuation across `1`.
* `RokickiConstant.eventuallyPeriodic_of_tendsto_coeff_mul`: the finite-alphabet step. If some
  nonzero polynomial multiple of a `0/1` power series has coefficients tending to zero, the
  coefficients take finitely many values, so they vanish eventually and the series is rational,
  hence its digits are eventually periodic.
* `RokickiConstant.not_differentiableOn_polynomial_mul_digitSeries`: no nonzero polynomial
  multiple of the digit series continues analytically to a disk of radius larger than one. In
  particular the series has no continuation to a larger disk with only finitely many poles.
* `RokickiConstant.szegoCoeffStatement_iff`: Szegő's theorem for `0/1` coefficients is equivalent
  to its analytic core, the existence of a polynomial multiplier with coefficients tending to zero.
* `RokickiConstant.hasNaturalBoundary_digitSeries_of_szego`: Szegő's theorem implies that the unit
  circle is the natural boundary of the digit series.

## The remaining analytic lemma

The natural boundary is reduced to `RokickiConstant.SzegoCoeffStatement`: for a `0/1` sequence `d`
whose series `∑ₖ dₖ zᵏ` continues analytically across some point of the unit circle, some nonzero
polynomial `Q` makes the coefficients of `Q · ∑ₖ dₖ zᵏ` tend to zero. This is equivalent to Szegő's
theorem (G. Szegő, *Über Potenzreihen mit endlich vielen verschiedenen Koeffizienten*,
Sitzungsber. Preuss. Akad. Wiss. 1922, 88–91), and is also implied by Carlson's theorem on power
series with integer coefficients (F. Carlson, Math. Z. 9 (1921), 1–13). Neither proof is
available in Mathlib: both bound coefficient expressions by Cauchy integrals over contours that
leave the disk along the arc of continuation.

The non-periodicity of the digits (`Real.not_eventuallyPeriodic_rokickiDigit`) is the only
arithmetic input; the results above that do not mention Szegő's theorem are unconditional.
-/

open Filter Topology Polynomial Finset
open scoped NNReal ENNReal

namespace RokickiConstant

/-! ### Genuine analytic continuation from the unit disk -/

/-- The power series `∑ₖ dₖ zᵏ` with coefficients `dₖ`, as a `tsum`. -/
noncomputable def binarySeries (d : ℕ → ℕ) (z : ℂ) : ℂ := ∑' k, (d k : ℂ) * z ^ k

/-- `F` continues analytically across `ζ`: some function analytic at `ζ` agrees with `F` on the
points of a neighbourhood of `ζ` that lie in the open unit disk. Only values of `F` inside the
disk are used, so the totalized value of a divergent `tsum` outside the disk plays no role. -/
def HasAnalyticContinuationAt (F : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g ζ ∧ ∀ᶠ z in 𝓝 ζ, ‖z‖ < 1 → g z = F z

/-- The unit circle is the natural boundary of `F`: `F` continues analytically across no point of
the circle. -/
def HasNaturalBoundary (F : ℂ → ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ HasAnalyticContinuationAt F ζ

/-- Continuation depends only on the values inside the open unit disk. -/
theorem HasAnalyticContinuationAt.congr {F G : ℂ → ℂ} {ζ : ℂ}
    (h : HasAnalyticContinuationAt F ζ) (hFG : ∀ z : ℂ, ‖z‖ < 1 → F z = G z) :
    HasAnalyticContinuationAt G ζ := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, he.mono fun z hz hz₁ ↦ (hz hz₁).trans (hFG z hz₁)⟩

/-- The natural boundary depends only on the values inside the open unit disk. -/
theorem HasNaturalBoundary.congr {F G : ℂ → ℂ} (h : HasNaturalBoundary F)
    (hFG : ∀ z : ℂ, ‖z‖ < 1 → F z = G z) : HasNaturalBoundary G :=
  fun ζ hζ hG ↦ h ζ hζ (hG.congr fun z hz ↦ (hFG z hz).symm)

theorem digitSeries_eq_mul_binarySeries (z : ℂ) :
    digitSeries z = z * binarySeries Real.rokickiDigit z := by
  rw [digitSeries, binarySeries, ← tsum_mul_left]
  congr 1
  ext k
  ring

theorem norm_natCast_mul_pow_le {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (z : ℂ) (k : ℕ) :
    ‖(d k : ℂ) * z ^ k‖ ≤ ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hd k)

theorem summable_binarySeries {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k ↦ (d k : ℂ) * z ^ k :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz)
    (norm_natCast_mul_pow_le hd z)

/-- A `0/1` series is analytic at every point of the open unit disk. -/
theorem analyticAt_binarySeries {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    AnalyticAt ℂ (binarySeries d) ζ := by
  set r := (‖ζ‖ + 1) / 2
  have hr : r < 1 := by simp only [r]; linarith
  have hζr : ‖ζ‖ < r := by simp only [r]; linarith
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' k, (d k : ℂ) * w ^ k) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k ↦ r ^ k)
      (summable_geometric_of_lt_one (by positivity) hr)
      (fun k ↦ ((differentiable_pow k).const_mul _).differentiableOn) Metric.isOpen_ball ?_
    intro k w hw
    refine (norm_natCast_mul_pow_le hd w k).trans ?_
    have hw' : ‖w‖ < r := by simpa using hw
    exact pow_le_pow_left₀ (norm_nonneg _) hw'.le k
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hζr))

/-- Inside the open unit disk the definition is satisfied by the series itself. -/
theorem hasAnalyticContinuationAt_binarySeries {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) {ζ : ℂ}
    (hζ : ‖ζ‖ < 1) : HasAnalyticContinuationAt (binarySeries d) ζ :=
  ⟨_, analyticAt_binarySeries hd hζ, Eventually.of_forall fun _ _ ↦ rfl⟩

/-- Inside the open unit disk the definition is satisfied by the digit series itself. -/
theorem hasAnalyticContinuationAt_digitSeries {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasAnalyticContinuationAt digitSeries ζ :=
  ⟨fun z ↦ z * binarySeries Real.rokickiDigit z,
    analyticAt_id.mul (analyticAt_binarySeries Real.rokickiDigit_le_one hζ),
    Eventually.of_forall fun z _ ↦ (digitSeries_eq_mul_binarySeries z).symm⟩

/-- On the unit circle the definition is satisfiable: the geometric series `∑ₖ zᵏ`, equal to
`(1 - z)⁻¹` on the disk, continues across `-1`. -/
theorem hasAnalyticContinuationAt_binarySeries_one_neg_one :
    HasAnalyticContinuationAt (binarySeries fun _ ↦ 1) (-1) := by
  refine ⟨fun z ↦ (1 - z)⁻¹, (analyticAt_const.sub analyticAt_id).inv (by norm_num),
    Eventually.of_forall fun z hz ↦ ?_⟩
  simp only [binarySeries, Nat.cast_one, one_mul]
  exact (tsum_geometric_of_norm_lt_one hz).symm

/-- Continuation of the digit series across a nonzero point gives continuation of the series
`∑ₖ bₖ zᵏ` and conversely. -/
theorem hasAnalyticContinuationAt_digitSeries_iff {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasAnalyticContinuationAt digitSeries ζ ↔
      HasAnalyticContinuationAt (binarySeries Real.rokickiDigit) ζ := by
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨fun z ↦ z⁻¹ * g z, (analyticAt_inv hζ).mul hg, ?_⟩
    filter_upwards [he, eventually_ne_nhds hζ] with z hz hz₀ hz₁
    rw [hz hz₁, digitSeries_eq_mul_binarySeries, inv_mul_cancel_left₀ hz₀]
  · rintro ⟨g, hg, he⟩
    refine ⟨fun z ↦ z * g z, analyticAt_id.mul hg, ?_⟩
    filter_upwards [he] with z hz hz₁
    rw [hz hz₁, digitSeries_eq_mul_binarySeries]

theorem hasNaturalBoundary_digitSeries_iff :
    HasNaturalBoundary digitSeries ↔ HasNaturalBoundary (binarySeries Real.rokickiDigit) :=
  forall₂_congr fun ζ hζ ↦ not_congr <|
    hasAnalyticContinuationAt_digitSeries_iff (by rintro rfl; simp at hζ)

/-! ### Divergence along the reals at `1` -/

/-- Along the reals, a `0/1` series with infinitely many ones tends to infinity at `1`. -/
theorem tendsto_norm_binarySeries_nhdsLT_one {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (h₁ : ∃ᶠ k in atTop, d k = 1) :
    Tendsto (fun r : ℝ ↦ ‖binarySeries d r‖) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨s, hs, hcard⟩ := (Nat.frequently_atTop_iff_infinite.mp h₁).exists_subset_card_eq m
  set N := s.sup id
  have hsN (k : ℕ) (hk : k ∈ s) : k ≤ N := Finset.le_sup (f := id) hk
  have hlim : Tendsto (fun r : ℝ ↦ (m : ℝ) * r ^ N) (𝓝[<] 1) (𝓝 m) := by
    simpa using (((continuous_pow N).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
      (m : ℝ)
  filter_upwards [hlim.eventually (lt_mem_nhds hm),
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr hr₀₁
  have hreal : binarySeries d r = ((∑' k, (d k : ℝ) * r ^ k : ℝ) : ℂ) := by
    rw [binarySeries, Complex.ofReal_tsum]
    push_cast
    rfl
  have hsum : Summable fun k ↦ (d k : ℝ) * r ^ k :=
    Summable.of_nonneg_of_le (fun k ↦ by have := hr₀₁.1; positivity)
      (fun k ↦ mul_le_of_le_one_left (by have := hr₀₁.1; positivity) (by exact_mod_cast hd k))
      (summable_geometric_of_lt_one hr₀₁.1.le hr₀₁.2)
  have hnn : 0 ≤ ∑' k, (d k : ℝ) * r ^ k := tsum_nonneg fun k ↦ by have := hr₀₁.1; positivity
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
  calc M ≤ m * r ^ N := hr.le
    _ = ∑ k ∈ s, r ^ N := by simp [hcard]
    _ ≤ ∑ k ∈ s, (d k : ℝ) * r ^ k := by
      refine sum_le_sum fun k hk ↦ ?_
      rw [show d k = 1 from hs hk, Nat.cast_one, one_mul]
      exact pow_le_pow_of_le_one hr₀₁.1.le hr₀₁.2.le (hsN k hk)
    _ ≤ ∑' k, (d k : ℝ) * r ^ k := hsum.sum_le_tsum s fun k _ ↦ by have := hr₀₁.1; positivity

/-- Along the reals, the digit series tends to infinity at `1`. -/
theorem tendsto_norm_digitSeries_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ ‖digitSeries r‖) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_norm_binarySeries_nhdsLT_one
    Real.rokickiDigit_le_one Real.frequently_rokickiDigit_eq_one).atTop_div_const
      (show (0 : ℝ) < 2 by norm_num))
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  rw [digitSeries_eq_mul_binarySeries, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hr.1])]
  have := norm_nonneg (binarySeries Real.rokickiDigit r)
  nlinarith [hr.1]

/-- A `0/1` series with infinitely many ones agrees near `1` inside the disk with no function
continuous at `1`. -/
theorem not_continuousAt_of_eventuallyEq_binarySeries_one {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (h₁ : ∃ᶠ k in atTop, d k = 1) {g : ℂ → ℂ} (hg : ContinuousAt g 1)
    (he : ∀ᶠ z in 𝓝 (1 : ℂ), ‖z‖ < 1 → g z = binarySeries d z) : False := by
  have hof : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hbound := ((hg.tendsto.comp hof).norm).eventually (gt_mem_nhds (lt_add_one ‖g 1‖))
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r : ℂ)‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hbig := tendsto_atTop.1 (tendsto_norm_binarySeries_nhdsLT_one hd h₁) (‖g 1‖ + 1)
  obtain ⟨r, hr₁, hr₂, hr₃, hr₄⟩ := (hbound.and ((hof.eventually he).and (hlt.and hbig))).exists
  simp only [Function.comp_apply] at hr₁
  rw [hr₂ hr₃] at hr₁
  linarith

theorem not_hasAnalyticContinuationAt_binarySeries_one {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (h₁ : ∃ᶠ k in atTop, d k = 1) : ¬ HasAnalyticContinuationAt (binarySeries d) 1 :=
  fun ⟨_, hg, he⟩ ↦ not_continuousAt_of_eventuallyEq_binarySeries_one hd h₁ hg.continuousAt he

/-- **No continuation across `1`.** The digit series agrees near `1` inside the disk with no
function analytic at `1`. -/
theorem not_hasAnalyticContinuationAt_digitSeries_one :
    ¬ HasAnalyticContinuationAt digitSeries 1 := by
  rw [hasAnalyticContinuationAt_digitSeries_iff one_ne_zero]
  exact not_hasAnalyticContinuationAt_binarySeries_one Real.rokickiDigit_le_one
    Real.frequently_rokickiDigit_eq_one

/-! ### The finite-alphabet step -/

theorem coeff_polynomial_mul_mk (Q : ℂ[X]) (a : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk a) =
      ∑ i ∈ range (n + 1), Q.coeff i * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Polynomial.coeff_coe]

/-- The coefficients of a polynomial multiple of a `0/1` series take finitely many values: past
the degree, each coefficient is determined by a window of digits of fixed length. -/
theorem finite_range_coeff_polynomial_mul (Q : ℂ[X]) {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) :
    (Set.range fun n ↦
      PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ))).Finite := by
  set D := Q.natDegree
  let w (v : Fin (D + 1) → Fin 2) : ℂ := ∑ i : Fin (D + 1), Q.coeff i * ((v i : ℕ) : ℂ)
  refine ((Set.finite_range w).union ((Set.finite_Iio D).image fun n ↦
    PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ)))).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < D
  · exact Or.inr ⟨n, hn, rfl⟩
  · refine Or.inl ⟨fun i ↦ ⟨d (n - i), by have := hd (n - i); omega⟩, ?_⟩
    dsimp only [w]
    rw [coeff_polynomial_mul_mk]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Q.coeff i * (d (n - i) : ℂ)) (D + 1)]
    refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), zero_mul]

/-- A sequence with finitely many values that tends to zero vanishes eventually. -/
theorem eventually_eq_zero_of_tendsto_of_finite_range {c : ℕ → ℂ} (hc : (Set.range c).Finite)
    (h : Tendsto c atTop (𝓝 0)) : ∀ᶠ n in atTop, c n = 0 := by
  have hne : ∀ᶠ n in atTop, ∀ v ∈ Set.range c \ {0}, c n ≠ v :=
    (hc.sdiff).eventually_all.2 fun v hv ↦ h.eventually_ne fun h₀ ↦ hv.2 h₀.symm
  filter_upwards [hne] with n hn
  by_contra h₀
  exact hn (c n) ⟨⟨n, rfl⟩, h₀⟩ rfl

/-- **The finite-alphabet step.** If the coefficients of a nonzero polynomial multiple of a `0/1`
series tend to zero, the digits are eventually periodic. -/
theorem eventuallyPeriodic_of_tendsto_coeff_mul {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (Q : ℂ[X])
    (hQ : Q ≠ 0) (h : Tendsto (fun n ↦
      PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ))) atTop (𝓝 0)) :
    ∃ p > 0, Function.EventuallyPeriodic d p := by
  obtain ⟨Q', hQQ', hdvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  simp only [map_zero, sub_zero] at hQQ' hdvd
  have hQ'₀ : Q'.coeff 0 ≠ 0 := fun h₀ ↦ hdvd (X_dvd_iff.mpr h₀)
  set m := rootMultiplicity 0 Q
  set D := PowerSeries.mk fun k ↦ (d k : ℂ)
  have hshift (n : ℕ) : PowerSeries.coeff (n + m) ((Q : PowerSeries ℂ) * D) =
      PowerSeries.coeff n ((Q' : PowerSeries ℂ) * D) := by
    rw [hQQ', Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
      PowerSeries.coeff_X_pow_mul]
  have h' : Tendsto (fun n ↦ PowerSeries.coeff n ((Q' : PowerSeries ℂ) * D)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hshift] using h.comp (tendsto_add_atTop_nat m)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_eq_zero_of_tendsto_of_finite_range (finite_range_coeff_polynomial_mul Q' hd) h')
  refine periodic_of_polynomial_mul_binarySeries d hd
    (PowerSeries.trunc N ((Q' : PowerSeries ℂ) * D)) Q' hQ'₀ (PowerSeries.ext fun n ↦ ?_)
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · exact hN n (by omega)

/-! ### No polynomial multiple continues to a larger disk -/

/-- Inside the disk, a polynomial multiple of a power series is the power series whose
coefficients are those of the formal product. -/
theorem hasSum_coeff_polynomial_mul_mk (Q : ℂ[X]) {a : ℕ → ℂ} {z s : ℂ}
    (ha : HasSum (fun n ↦ a n * z ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk a) * z ^ n)
      (Q.eval z * s) := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    simp only [Polynomial.coe_add, add_mul, map_add, eval_add]
    exact hP.add hR
  | monomial j q =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, eval_mul, eval_C, eval_pow, eval_X, ← hasSum_nat_add_iff' j]
    have h₀ : ∑ i ∈ range j, PowerSeries.coeff i
        (PowerSeries.C q * PowerSeries.X ^ j * PowerSeries.mk a) * z ^ i = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (not_le.mpr (mem_range.mp hi)), mul_zero, zero_mul]
    rw [h₀, sub_zero]
    convert ha.mul_left (q * z ^ j) using 1
    ext n
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), Nat.add_sub_cancel, PowerSeries.coeff_mk, pow_add]
    ring

/-- **No polynomial multiple of a non-periodic `0/1` series continues to a larger disk.** The
coefficients of such a continuation would decay geometrically by the Cauchy estimates, and the
finite-alphabet step makes the digits eventually periodic. -/
theorem eventuallyPeriodic_of_differentiableOn_polynomial_mul {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (Q : ℂ[X]) (hQ : Q ≠ 0) {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (he : ∀ z : ℂ, ‖z‖ < 1 → g z = Q.eval z * binarySeries d z) :
    ∃ p > 0, Function.EventuallyPeriodic d p := by
  set c : ℕ → ℂ := fun n ↦
    PowerSeries.coeff n ((Q : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ)) with hc
  refine eventuallyPeriodic_of_tendsto_coeff_mul hd Q hQ ?_
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, ‖c n‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((finite_range_coeff_polynomial_mul Q hd).image (‖·‖)).bddAbove
    exact ⟨B, fun n ↦ hB ⟨c n, ⟨n, rfl⟩, rfl⟩⟩
  set C := FormalMultilinearSeries.ofScalars ℂ c
  have hCr : (1 : ℝ≥0∞) ≤ C.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ C.le_radius_of_bound B fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hr₁ : (r : ℝ) ≤ 1 := by exact_mod_cast (show (r : ℝ≥0∞) ≤ 1 from hr.le)
    calc ‖c n‖ * (r : ℝ) ^ n ≤ ‖c n‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ r.2 hr₁) (norm_nonneg _)
      _ ≤ B := by simpa using hB n
  have hCg : HasFPowerSeriesAt g C 0 := by
    refine (C.hasFPowerSeriesOnBall (zero_lt_one.trans_le hCr)).hasFPowerSeriesAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hz₁ : ‖z‖ < 1 := by simpa using hz
    change FormalMultilinearSeries.ofScalarsSum c z = g z
    rw [FormalMultilinearSeries.ofScalars_sum_eq, he z hz₁]
    simp only [smul_eq_mul]
    exact (hasSum_coeff_polynomial_mul_mk Q (summable_binarySeries hd hz₁).hasSum).tsum_eq
  obtain ⟨R', hR'₁, hR'R⟩ := exists_between hR
  lift R' to ℝ≥0 using (by linarith)
  have hP := (hg.mono (Metric.closedBall_subset_ball hR'R)).hasFPowerSeriesOnBall
    (show (0 : ℝ≥0) < R' by exact_mod_cast zero_lt_one.trans hR'₁)
  have hPC := hP.hasFPowerSeriesAt.eq_formalMultilinearSeries hCg
  obtain ⟨r, hr₁, hrR'⟩ := exists_between (show (1 : ℝ≥0) < R' by exact_mod_cast hR'₁)
  have hrC : (r : ℝ≥0∞) < C.radius :=
    lt_of_lt_of_le (by exact_mod_cast hrR') (hPC ▸ hP.r_le)
  refine squeeze_zero_norm (fun n ↦ ?_) (C.summable_norm_mul_pow hrC).tendsto_atTop_zero
  rw [FormalMultilinearSeries.ofScalars_norm]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast hr₁.le))

/-- **No polynomial multiple of the digit series continues to a larger disk.** If `Q` is a nonzero
polynomial and `g` is holomorphic on a disk of radius `R > 1`, then `g` differs from
`Q · digitSeries` somewhere in the unit disk. Taking `Q` to clear the poles shows that the digit
series has no meromorphic continuation with finitely many poles to a larger disk. -/
theorem not_differentiableOn_polynomial_mul_digitSeries (Q : ℂ[X]) (hQ : Q ≠ 0) {R : ℝ}
    (hR : 1 < R) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) :
    ¬ ∀ z : ℂ, ‖z‖ < 1 → g z = Q.eval z * digitSeries z := by
  intro he
  obtain ⟨p, hp, hper⟩ := eventuallyPeriodic_of_differentiableOn_polynomial_mul
    Real.rokickiDigit_le_one (Q * X) (mul_ne_zero hQ X_ne_zero) hR hg fun z hz ↦ by
      rw [he z hz, digitSeries_eq_mul_binarySeries, eval_mul, eval_X, mul_assoc]
  exact Real.not_eventuallyPeriodic_rokickiDigit hp hper

/-- No complex rational function represents the generating function on the open unit disk. -/
theorem digitSeries_not_complexPolynomial_quotient (P Q : ℂ[X]) (hQ : Q ≠ 0) :
    ¬ ∀ z : ℂ, ‖z‖ < 1 → P.eval z = Q.eval z * digitSeries z :=
  not_differentiableOn_polynomial_mul_digitSeries Q hQ (R := 2) (by norm_num)
    P.differentiable.differentiableOn

/-! ### Reduction of the natural boundary to Szegő's theorem -/

/-- **Szegő's theorem** for `0/1` coefficients: a `0/1` series that continues analytically across
some point of the unit circle has eventually periodic coefficients. -/
def SzegoStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ k, d k ≤ 1) → ∀ ζ : ℂ, ‖ζ‖ = 1 →
    HasAnalyticContinuationAt (binarySeries d) ζ → ∃ p > 0, Function.EventuallyPeriodic d p

/-- The analytic core of Szegő's theorem for `0/1` coefficients: continuation across some point of
the unit circle yields a nonzero polynomial multiplier whose product with the series has
coefficients tending to zero. -/
def SzegoCoeffStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ k, d k ≤ 1) → ∀ ζ : ℂ, ‖ζ‖ = 1 →
    HasAnalyticContinuationAt (binarySeries d) ζ → ∃ Q : ℂ[X], Q ≠ 0 ∧
      Tendsto (fun n ↦ PowerSeries.coeff n
        ((Q : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ))) atTop (𝓝 0)

theorem one_sub_X_pow_ne_zero {p : ℕ} (hp : 0 < p) : (1 - X ^ p : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q : ℂ[X] ↦ q.coeff 0) h
  simp [coeff_X_pow, hp.ne] at this

/-- An eventually periodic sequence with period `p` is annihilated, past some index, by `1 - Xᵖ`. -/
theorem tendsto_coeff_one_sub_X_pow_mul {d : ℕ → ℕ} {p : ℕ}
    (hper : Function.EventuallyPeriodic d p) :
    Tendsto (fun n ↦ PowerSeries.coeff n
      (((1 - X ^ p : ℂ[X]) : PowerSeries ℂ) * PowerSeries.mk fun k ↦ (d k : ℂ))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hper
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (N + p)] with n hn
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, sub_mul,
    one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  have h := hN (n - p) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  rw [h, sub_self]

/-- Szegő's theorem for `0/1` coefficients is equivalent to its analytic core; the finite-alphabet
step is the forward direction. -/
theorem szegoCoeffStatement_iff : SzegoCoeffStatement ↔ SzegoStatement := by
  constructor
  · intro h d hd ζ hζ hc
    obtain ⟨Q, hQ, ht⟩ := h d hd ζ hζ hc
    exact eventuallyPeriodic_of_tendsto_coeff_mul hd Q hQ ht
  · intro h d hd ζ hζ hc
    obtain ⟨p, hp, hper⟩ := h d hd ζ hζ hc
    exact ⟨1 - X ^ p, one_sub_X_pow_ne_zero hp, tendsto_coeff_one_sub_X_pow_mul hper⟩

/-- **Natural boundary, conditional on Szegő's theorem.** The digits are not eventually periodic,
so Szegő's theorem makes the unit circle the natural boundary of the digit series. -/
theorem hasNaturalBoundary_digitSeries_of_szego (h : SzegoStatement) :
    HasNaturalBoundary digitSeries := by
  rw [hasNaturalBoundary_digitSeries_iff]
  intro ζ hζ hc
  obtain ⟨p, hp, hper⟩ := h _ Real.rokickiDigit_le_one ζ hζ hc
  exact Real.not_eventuallyPeriodic_rokickiDigit hp hper

/-- The natural boundary of the digit series follows from the analytic core of Szegő's theorem. -/
theorem hasNaturalBoundary_digitSeries_of_szegoCoeff (h : SzegoCoeffStatement) :
    HasNaturalBoundary digitSeries :=
  hasNaturalBoundary_digitSeries_of_szego (szegoCoeffStatement_iff.mp h)

end RokickiConstant
