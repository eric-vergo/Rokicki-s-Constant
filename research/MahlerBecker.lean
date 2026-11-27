/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerBeckerTargets
import research.MahlerKernel

/-!
# Radix sections of shifted power series dilations
-/

open PowerSeries
open scoped Polynomial

namespace RokickiConstant

variable {K : Type} [Field K]

/-- Retain coefficients at indices congruent to `r` modulo `b` and renumber them. -/
noncomputable def radixSection (b r : ℕ) : PowerSeries K →ₗ[K] PowerSeries K where
  toFun F := mk fun n ↦ coeff (n * b + r) F
  map_add' F G := by ext n; simp
  map_smul' a F := by ext n; simp

private theorem section_small {b r t : ℕ} (hb : b ≠ 0) (hr : r < b) (ht : t < b)
    (F : PowerSeries K) :
    radixSection b r (X ^ t * expand b hb F) = if t = r then F else 0 := by
  ext n
  simp only [radixSection, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  split_ifs with he
  · subst t
    rw [coeff_X_pow_mul, Nat.mul_comm, coeff_expand_mul]
  · rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_expand_of_not_dvd, map_zero]
      intro hd
      obtain ⟨u, hu⟩ := hd
      have heq : n * b + r = u * b + t := by rw [Nat.mul_comm u]; omega
      have := congrArg (· % b) heq
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at this
      exact he this.symm
    · simp

/-- A section of a shifted dilation is zero outside its unique residue, and divides the
monomial shift by the radix at that residue. -/
theorem radixSection_X_pow_mul_expand {b r : ℕ} (hb : b ≠ 0) (hr : r < b)
    (u : ℕ) (F : PowerSeries K) :
    radixSection b r (X ^ u * expand b hb F) =
      if u % b = r then X ^ (u / b) * F else 0 := by
  have he : (X ^ u * expand b hb F : PowerSeries K) =
      X ^ (u % b) * expand b hb (X ^ (u / b) * F) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul, ← mul_assoc, ← pow_add,
      Nat.mod_add_div]
  rw [he, section_small hb hr (Nat.mod_lt _ (Nat.pos_of_ne_zero hb))]

private theorem radixSection_shiftedPolynomial {b r D u : ℕ} (hb : 2 ≤ b) (hr : r < b)
    (hu : u ≤ D) (P : K[X]) (hP : P.natDegree ≤ D) (G : PowerSeries K)
    (V : Submodule K (PowerSeries K)) (hV : ∀ v ≤ D, X ^ v * G ∈ V) :
    radixSection b r (X ^ u * (P : PowerSeries K) * expand b (by omega) G) ∈ V := by
  classical
  let f : K[X] →ₗ[K] PowerSeries K :=
    (radixSection b r).comp ((LinearMap.mulLeft K (X ^ u * expand b (by omega) G)).comp
      (Polynomial.coeToPowerSeries.algHom K).toLinearMap)
  change radixSection b r _ ∈ V
  have hh : radixSection b r (X ^ u * (P : PowerSeries K) * expand b (by omega) G) = f P := by
    simp only [f, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
    congr 1
    change _ = (X ^ u * _) * (P : PowerSeries K)
    ring
  rw [hh, P.as_sum_range_C_mul_X_pow, map_sum]
  apply V.sum_mem
  intro t ht
  have htD : t ≤ D := by have := Finset.mem_range.mp ht; omega
  have hv : (u + t) / b ≤ D := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_right D hb
    omega
  have hf : f (Polynomial.C (P.coeff t) * Polynomial.X ^ t) =
      P.coeff t • radixSection b r (X ^ (u + t) * expand b (by omega) G) := by
    rw [← map_smul]
    change radixSection b r ((X ^ u * _) * (((Polynomial.C _ * Polynomial.X ^ t : K[X]) :
      PowerSeries K))) = radixSection b r _
    congr 1
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      pow_add, Algebra.smul_def]
    change _ = C _ * _
    ring
  rw [hf, radixSection_X_pow_mul_expand (by omega) hr]
  apply V.smul_mem
  split_ifs
  · exact hV _ hv
  · exact V.zero_mem

/-- Normalization at the undilated term yields a finite-dimensional space containing the
series and stable under every single-digit section. -/
theorem HasAffineMahlerEquation.exists_fg_shift_section_stable {b : ℕ} (hb : 2 ≤ b) (B : ℕ)
    {F : PowerSeries K} (h : HasAffineMahlerEquation K b (by omega) F) :
    ∃ V : Submodule K (PowerSeries K), V.FG ∧ (∀ u ≤ B, X ^ u * F ∈ V ∧ X ^ u ∈ V) ∧
      ∀ r < b, ∀ G ∈ V, radixSection b r G ∈ V := by
  classical
  obtain ⟨d, Q, P, hP⟩ := h
  let D := B + (Q.natDegree + ∑ i, (P i).natDegree)
  let G (j : ℕ) := expand (b ^ j) (pow_ne_zero _ (by omega)) F
  let gen (i : Fin (D + 1) × Option (Fin (d + 1))) :=
    X ^ i.1.val * i.2.elim 1 (fun j ↦ G j.val)
  let V := Submodule.span K (Set.range gen)
  have gen_mem (u j : ℕ) (hu : u ≤ D) (hj : j ≤ d) : X ^ u * G j ∈ V :=
    Submodule.subset_span ⟨(⟨u, by omega⟩, some ⟨j, by omega⟩), rfl⟩
  have poly_mem (u : ℕ) (hu : u ≤ D) : X ^ u * (1 : PowerSeries K) ∈ V :=
    Submodule.subset_span ⟨(⟨u, by omega⟩, none), rfl⟩
  have hG (j : ℕ) : G (j + 1) = expand b (by omega) (G j) := by
    simpa only [G, pow_succ'] using
      expand_mul b (by omega) (b ^ j) (pow_ne_zero _ (by omega)) F
  refine ⟨V, Submodule.fg_span (Set.finite_range _), ?_, ?_⟩
  · intro u hu
    have hD : u ≤ D := hu.trans (Nat.le_add_right _ _)
    exact ⟨by simpa [G] using gen_mem u 0 hD (Nat.zero_le _), by simpa using poly_mem u hD⟩
  intro r hr
  change V ≤ V.comap (radixSection b r)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨u, hu⟩, idx⟩, rfl⟩
  rcases idx with _ | ⟨j, hj⟩
  · change radixSection b r (X ^ u * (1 : PowerSeries K)) ∈ V
    rw [show (1 : PowerSeries K) = expand b (by omega) 1 from (map_one _).symm,
      radixSection_X_pow_mul_expand (by omega) hr]
    split_ifs
    · exact poly_mem _ ((Nat.div_le_self _ _).trans (by omega))
    · exact V.zero_mem
  change radixSection b r (X ^ u * G j) ∈ V
  cases j with
  | zero =>
    have hzero : G 0 = (Q : PowerSeries K) + ∑ i, (P i : PowerSeries K) * G (i.val + 1) := by
      simpa [G] using hP
    rw [hzero, mul_add, map_add, Finset.mul_sum, map_sum]
    apply V.add_mem
    · simpa using radixSection_shiftedPolynomial (D := D) hb hr (by omega : u ≤ D) Q
        ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) (1 : PowerSeries K) V poly_mem
    apply V.sum_mem
    intro i _
    rw [← mul_assoc, hG]
    exact radixSection_shiftedPolynomial (D := D) hb hr (by omega) (P i)
      ((Finset.single_le_sum (fun x _ ↦ Nat.zero_le (P x).natDegree) (Finset.mem_univ i)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) _ V
      (fun v hv ↦ gen_mem v i.val hv (Nat.le_of_lt i.isLt))
  | succ j =>
    rw [hG, radixSection_X_pow_mul_expand (by omega) hr]
    split_ifs
    · exact gen_mem _ _ ((Nat.div_le_self _ _).trans (by omega)) (by omega)
    · exact V.zero_mem

/-- Every normalized polynomial Mahler recurrence gives finite linear rank of the entire
radix kernel of its coefficient sequence. -/
theorem fg_radixKernel_of_section_stable {b : ℕ} (hb : 2 ≤ b) {F : PowerSeries K}
    {V : Submodule K (PowerSeries K)} (hfg : V.FG) (hF : F ∈ V)
    (hclosed : ∀ r < b, ∀ G ∈ V, radixSection b r G ∈ V) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  let c : PowerSeries K →ₗ[K] (ℕ → K) := LinearMap.pi fun n ↦ coeff n
  apply (hfg.map c).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨m, r, hr, rfl⟩
  induction m generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    exact ⟨F, hF, by funext n; simp [c]⟩
  | succ m ih =>
    obtain ⟨G, hG, he⟩ := ih _ (Nat.mod_lt r (pow_pos (by omega) m))
    have ht : r / b ^ m < b := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)).mpr
      (by simpa [pow_succ', Nat.mul_comm] using hr)
    refine ⟨radixSection b (r / b ^ m) G, hclosed _ ht _ hG, ?_⟩
    funext n
    simp only [c, LinearMap.pi_apply, radixSection, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coeff_mk]
    have hh := congrFun he (n * b + r / b ^ m)
    change coeff _ G = _ at hh
    rw [hh]
    congr 1
    rw [Nat.add_mul, Nat.mul_assoc, ← pow_succ', Nat.add_assoc,
      Nat.div_add_mod']

/-- Every polynomial multiple of a solution to an affine normalized recurrence, plus any
polynomial, has finite kernel rank. -/
theorem HasAffineMahlerEquation.fg_radixKernel_polynomial {b : ℕ} (hb : 2 ≤ b)
    {F : PowerSeries K} (h : HasAffineMahlerEquation K b (by omega) F) (A B : K[X]) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n
      ((A : PowerSeries K) + (B : PowerSeries K) * F))).FG := by
  obtain ⟨V, hfg, hmem, hclosed⟩ := h.exists_fg_shift_section_stable hb
    (max A.natDegree B.natDegree)
  apply fg_radixKernel_of_section_stable hb hfg _ hclosed
  have hp (P : K[X]) (G : PowerSeries K) (hm : ∀ u ≤ P.natDegree, X ^ u * G ∈ V) :
      (P : PowerSeries K) * G ∈ V := by
    let f := (LinearMap.mulRight K G).comp
      (Polynomial.coeToPowerSeries.algHom (R := K) K).toLinearMap
    have he : (P : PowerSeries K) * G = f P := by simp [f]
    rw [he, P.as_sum_range_C_mul_X_pow, map_sum]
    apply V.sum_mem
    intro u hu
    have hval := V.smul_mem (P.coeff u) (hm u (by have := Finset.mem_range.mp hu; omega))
    simpa [f, smul_eq_C_mul, mul_assoc] using hval
  apply V.add_mem
  · simpa using hp A 1 (fun u hu ↦ by simpa using (hmem u (hu.trans (le_max_left ..))).2)
  · exact hp B F (fun u hu ↦ (hmem u (hu.trans (le_max_right ..))).1)

/-- Every solution of a normalized affine recurrence has finite kernel rank. -/
theorem HasAffineMahlerEquation.fg_radixKernel {b : ℕ} (hb : 2 ≤ b)
    {F : PowerSeries K} (h : HasAffineMahlerEquation K b (by omega) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  simpa using h.fg_radixKernel_polynomial hb 0 1

/-- A homogeneous normalized equation is the case of zero polynomial forcing. -/
theorem HasNormalizedMahlerEquation.toAffine {b : ℕ} {hb : b ≠ 0} {F : PowerSeries K}
    (h : HasNormalizedMahlerEquation K b hb F) : HasAffineMahlerEquation K b hb F := by
  obtain ⟨d, P, hP⟩ := h
  exact ⟨d, 0, P, by simpa using hP⟩

/-- A homogeneous normalized Mahler equation gives finite linear rank of the radix kernel. -/
theorem HasNormalizedMahlerEquation.fg_radixKernel {b : ℕ} (hb : 2 ≤ b)
    {F : PowerSeries K} (h : HasNormalizedMahlerEquation K b (by omega) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG :=
  h.toAffine.fg_radixKernel hb

end RokickiConstant
