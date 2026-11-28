/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DisplacementRounding
import research.SectionDisplacementTargets

/-! # Rational countermodels with a prescribed proportional displacement -/

open Filter Set Real
open scoped Topology
namespace RokickiConstant.ErdosResidueTargets

private theorem tendsto_natSqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b*b)).mono fun _ h ↦ Nat.le_sqrt.mpr h

private theorem tendsto_natSqrt_div :
    Tendsto (fun n : ℕ ↦ (n.sqrt : ℝ)/n) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h
  change (n.sqrt:ℝ)/n ≤ (√(n:ℝ))⁻¹
  rw [← sqrt_div_self]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' n

private theorem sub_sqrt_mono : Monotone (fun n : ℕ ↦ n-n.sqrt) := by
  apply monotone_nat_of_le_succ
  intro n
  change n-n.sqrt ≤ n+1-(n+1).sqrt
  have h : (n+1).sqrt ≤ n.sqrt+1 := Nat.sqrt_succ_le_succ_sqrt n
  omega

private noncomputable def height (N : ℕ) (c : ℝ) (n : ℕ) : ℕ :=
  if n < N then 0 else ⌊c*((n-n.sqrt:ℕ):ℝ)⌋₊

private theorem height_mono (N : ℕ) {c : ℝ} (hc : 0≤c) : Monotone (height N c) := by
  intro i j hij
  unfold height
  split_ifs <;> try omega
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast sub_sqrt_mono hij) hc)

private theorem height_le (N : ℕ) {c : ℝ} (hc : c ∈ Icc 0 1) (n : ℕ) :
    height N c n ≤ n-n.sqrt := by
  unfold height
  split_ifs
  · omega
  · apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc.2

private theorem tendsto_height_div (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (height N c n : ℝ)/n) atTop (𝓝 c) := by
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_natSqrt_div).const_mul c
  have h₂ := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ ↦ c*(1-(n.sqrt:ℝ)/n)) atTop (𝓝 c) := by simpa using h₁
  have hlower := hupper.sub h₂
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have he := Nat.cast_sub (R := ℝ) (Nat.sqrt_le_self n)
    have hheight : height N c n = ⌊c*((n-n.sqrt:ℕ):ℝ)⌋₊ := by
      simp [height,show ¬n<N by omega]
    rw [hheight,he]
  · have hf := Nat.lt_floor_add_one (c*((n:ℝ)-n.sqrt))
    field_simp
    linarith
  · have hle : (n.sqrt:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
    have hf := Nat.floor_le (mul_nonneg hc (sub_nonneg.mpr hle))
    field_simp
    linarith

private theorem rounded_div (M N : ℕ) {c : ℝ} (hc : c ∈ Icc 0 1) (hM : 0<M) :
    Tendsto (fun n : ℕ ↦ (roundOffset M (height N c n):ℝ)/n) atTop (𝓝 c) := by
  have ht := tendsto_height_div N hc.1
  have herr := (tendsto_natSqrt_div.add ((tendsto_const_nhds (x := (M^2:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop))
  simp only [add_zero] at herr
  have hlow := ht.sub herr
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let t := height N c n
    have hs := Nat.sqrt_le_sqrt ((height_le N hc n).trans (Nat.sub_le _ _))
    change t.sqrt ≤ n.sqrt at hs
    have hr : t ≤ roundOffset M t + n.sqrt + M^2 := by
      by_cases hh : M ≤ t.sqrt
      · have := le_roundOffset_add_sqrt hM hh; omega
      · have h := Nat.sqrt_lt.mp (lt_of_not_ge hh)
        rw [pow_two]; omega
    have hR : (t:ℝ) ≤ roundOffset M t+n.sqrt+(M:ℝ)^2 := by exact_mod_cast hr
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    change (t:ℝ)/n - ((n.sqrt:ℝ)/n + (M:ℝ)^2/n) ≤ (roundOffset M t:ℝ)/n
    field_simp
    linarith
  · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast roundOffset_le M (height N c n)) (Nat.cast_nonneg _)

/-- Every prescribed slope, including zero and one, is attained by a rational weighted sum. -/
theorem rationalSumWithDisplacement_proof : rationalSumWithDisplacement := by
  intro M N hM c hc
  let h := height (N+1) c
  let f := roundOffset M ∘ h
  have hfmono : Monotone f := (roundOffset_mono M).comp (height_mono _ hc.1)
  have hfbound (n : ℕ) : f n ≤ n-n.sqrt := (roundOffset_le _ _).trans (height_le _ hc n)
  have hprefix {n : ℕ} (hn : n<N+1) : f n=0 := by
    have hh : h n=0 := by simp [h,height,hn]
    exact Nat.le_zero.mp ((roundOffset_le M (h n)).trans_eq hh)
  have hfdiv {m : ℕ} (hm : 0 < m) : ∀ᶠ n in atTop, m ∣ f n := by
    rcases hc.1.eq_or_lt with hzero | hpos
    · subst c
      exact Eventually.of_forall fun n ↦ by
        have hh : h n=0 := by simp [h,height]
        rw [show f n=0 from Nat.le_zero.mp ((roundOffset_le M (h n)).trans_eq hh)]
        exact dvd_zero _
    · have hh := (tendsto_height_div (N+1) hc.1).pos_mul_atTop hpos tendsto_natCast_atTop_atTop
      have hcast : Tendsto (fun n ↦ (h n : ℝ)) atTop atTop := hh.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0))
      exact tendsto_natCast_atTop_iff.mp hcast (eventually_dvd_roundOffset hM hm)
  have hs : Summable (fun n ↦ (f n:ℝ)/2^(n+1)) := by
    have hg := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := 1/2) (by norm_num)).div_const 2
    apply Summable.of_nonneg_of_le (fun _ ↦ by positivity) _ hg
    intro n
    simp only [pow_one,one_div_pow,←div_eq_mul_one_div,div_div,←pow_succ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hfbound n).trans (Nat.sub_le _ _)) (by positivity)
  obtain ⟨q,y,⟨⟨hym,hyp,hymod⟩,hyb,hydiv⟩,hy⟩ := exists_rational_translate (N := N+1) hM
    tendsto_natSqrt (-(∑' n, (f n:ℝ)/2^(n+1)))
  refine ⟨q,fun n ↦ y n+f n,⟨⟨fun _ _ h ↦ Nat.add_lt_add_of_lt_of_le (hym h) (hfmono h.le),
    fun n hn ↦ by simp [hyp n hn,hprefix hn],fun n ↦ ?_⟩,fun n ↦ ?_,fun m hm ↦ ?_⟩,
    ?_,?_⟩
  · simpa [f] using (hymod n).add (dvd_roundOffset M (h n)).modEq_zero_nat
  · have hh := hyb n
    have hf := hfbound n
    have hr := Nat.sqrt_le_self n
    change p n ≤ y n+f n ∧ y n+f n ≤ p n+n
    omega
  · filter_upwards [hydiv m hm,hfdiv hm] with n hy hf
    simpa using hy.add hf.modEq_zero_nat
  · have hv := hy.add hs.hasSum
    simpa [hasValue,add_div] using hv
  · have hbase : Tendsto (fun n ↦ ((y n:ℝ)-p n)/n) atTop (𝓝 0) := by
      apply squeeze_zero _ _ tendsto_natSqrt_div
      · exact fun n ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast (hyb n).1)) (Nat.cast_nonneg _)
      · intro n
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h : (y n:ℝ) ≤ p n + (n.sqrt:ℝ) := by exact_mod_cast (hyb n).2
        linarith
    have hv := hbase.add (rounded_div M (N+1) hc hM)
    rw [zero_add] at hv
    apply hv.congr
    intro n
    change ((y n:ℝ)-p n)/n+(f n:ℝ)/n=_
    push_cast
    ring

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.rationalSumWithDisplacement_proof
