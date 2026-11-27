/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerDenominatorReduction
import RokickiConstant.General.ReductionModP

/-!
# Polynomial relations among the dilations of a finite-rank-obstructed series
-/

open PowerSeries
open scoped Polynomial

namespace RokickiConstant

variable {K : Type} [Field K]

private noncomputable def dilate (b : ℕ) (hb : b ≠ 0) (F : PowerSeries K) (j : ℕ) :=
  expand (b ^ j) (pow_ne_zero j hb) F

private theorem dilate_succ {b : ℕ} (hb : b ≠ 0) (F : PowerSeries K) (j : ℕ) :
    dilate b hb F (j + 1) = expand b hb (dilate b hb F j) := by
  simpa only [dilate, pow_succ'] using expand_mul b hb (b ^ j) (pow_ne_zero _ hb) F

private noncomputable def positiveSpan (b : ℕ) (hb : b ≠ 0) (F : PowerSeries K) :=
  Submodule.span K[X] (Set.range fun j ↦ dilate b hb F (j + 1))

private theorem expand_mem_positiveSpan {b : ℕ} (hb : b ≠ 0) {F G : PowerSeries K}
    (h : G ∈ positiveSpan b hb F) : expand b hb G ∈ positiveSpan b hb F := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j + 1, dilate_succ hb F (j + 1)⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using (positiveSpan b hb F).add_mem hx hy
  | smul p x _ hx =>
    have hh := (positiveSpan b hb F).smul_mem (Polynomial.expand K b p) hx
    change (Polynomial.expand K b p : PowerSeries K) * _ ∈ _ at hh
    change expand b hb ((p : PowerSeries K) * x) ∈ _
    simpa only [map_mul, ← coe_polynomial_expand] using hh

/-- A nonzero polynomial multiple of the undilated series in the positive dilation span
forces finite kernel rank whenever all unit polynomial denominators can be cleared. -/
private theorem fg_of_mem_positiveSpan {b : ℕ} (hb : 2 ≤ b)
    (hc : ∀ D : K[X], D.coeff 0 ≠ 0 → ∃ H : K[X], H.coeff 0 ≠ 0 ∧
      ∀ j, D * H ∣ Polynomial.expand K (b ^ (j + 1)) H)
    {F : PowerSeries K} {P : K[X]} (hP : P ≠ 0)
    (h : (P : PowerSeries K) * F ∈ positiveSpan b (by omega) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  classical
  obtain ⟨D, he, hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at he hn
  obtain ⟨H, hH, hDH⟩ := hc D hn
  obtain ⟨c, hsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let d := c.support.sup id + 1
  have hs : c.support ⊆ Finset.range d := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [c.sum_of_support_subset hs _ (by simp)] at hsum
  rw [he, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hsum
  apply fg_radixKernel_of_clearing_polynomial hb (P.rootMultiplicity 0) d
    (fun i ↦ c i.val) D H hn hH hDH
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  exact hsum.symm

/-- A polynomial forcing term can be eliminated inside the span of positive dilations. -/
private theorem fg_of_sub_mem_positiveSpan {b : ℕ} (hb : 2 ≤ b)
    (hc : ∀ D : K[X], D.coeff 0 ≠ 0 → ∃ H : K[X], H.coeff 0 ≠ 0 ∧
      ∀ j, D * H ∣ Polynomial.expand K (b ^ (j + 1)) H)
    {F : PowerSeries K} {P Q : K[X]} (hP : P ≠ 0)
    (h : (P : PowerSeries K) * F - Q ∈ positiveSpan b (by omega) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    exact fg_of_mem_positiveSpan hb hc hP (by simpa using h)
  let V := positiveSpan b (by omega) F
  let A := Polynomial.expand K b Q
  have hF : expand b (by omega) F ∈ V := Submodule.subset_span ⟨0, by simp [dilate]⟩
  have he := expand_mem_positiveSpan (by omega : b ≠ 0) h
  rw [map_sub, map_mul, ← coe_polynomial_expand, ← coe_polynomial_expand] at he
  have hp := V.smul_mem (Polynomial.expand K b P) hF
  have ha : (A : PowerSeries K) ∈ V := by
    convert V.sub_mem hp he using 1
    change (A : PowerSeries K) = (Polynomial.expand K b P : PowerSeries K) * _ - (_ - _)
    dsimp [A]
    ring
  have h1 := V.smul_mem A h
  have h2 := V.smul_mem Q ha
  have hA : A ≠ 0 := by
    simpa [A] using (Polynomial.expand_injective (R := K) (by omega : 0 < b)).ne hQ
  apply fg_of_mem_positiveSpan hb hc (P := A * P) (mul_ne_zero hA hP)
  convert V.add_mem h1 h2 using 1
  change ((A * P : K[X]) : PowerSeries K) * F = (A : PowerSeries K) * _ + (Q : PowerSeries K) * _
  rw [Polynomial.coe_mul]
  ring

private theorem fg_radixKernel_of_expand {b : ℕ} (hb : 2 ≤ b) (F : PowerSeries K) (j : ℕ)
    (h : (Submodule.span K (radixKernel b fun n ↦ coeff n (dilate b (by omega) F j))).FG) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG := by
  apply h.of_le
  apply Submodule.span_mono
  rintro _ ⟨m, r, hr, rfl⟩
  refine ⟨m + j, r * b ^ j, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hr (pow_pos (by omega) _)
  funext n
  change coeff _ F = coeff _ (expand _ _ F)
  rw [pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm _ (b ^ j), coeff_expand_mul]

/-- Infinite kernel rank of the coefficients implies independence of all dilations with
one, provided every polynomial denominator with nonzero constant term can be cleared. -/
theorem linearIndependent_dilates_of_kernelRank {b : ℕ} (hb : 2 ≤ b)
    (hc : ∀ D : K[X], D.coeff 0 ≠ 0 → ∃ H : K[X], H.coeff 0 ≠ 0 ∧
      ∀ j, D * H ∣ Polynomial.expand K (b ^ (j + 1)) H)
    {F : PowerSeries K} (hF : ¬ (Submodule.span K (radixKernel b fun n ↦ coeff n F)).FG) :
    LinearIndependent K[X] fun i : Option ℕ ↦ i.elim 1 (fun j ↦
      expand (b ^ j) (pow_ne_zero _ (by omega)) F) := by
  classical
  let v (j : ℕ) := dilate b (by omega) F j
  have hiter (j k : ℕ) : dilate b (by omega) (v j) k = v (j + k) := by
    simpa only [v, dilate, pow_add, Nat.mul_comm (b ^ j)] using
      (expand_mul (b ^ k) (pow_ne_zero _ (by omega)) (b ^ j) (pow_ne_zero _ (by omega)) F).symm
  have hfinite (n j : ℕ) (c : Fin n → K[X]) (Q : K[X])
      (h : (Q : PowerSeries K) + ∑ i, (c i : PowerSeries K) * v (j + i.val) = 0) :
      Q = 0 ∧ ∀ i, c i = 0 := by
    induction n generalizing j Q with
    | zero =>
      exact ⟨by simpa using h, fun i ↦ i.elim0⟩
    | succ n ih =>
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ] at h
      have hc0 : c 0 = 0 := by
        by_contra hn
        apply hF (fg_radixKernel_of_expand hb F j _)
        apply fg_of_sub_mem_positiveSpan hb hc (P := c 0) (Q := -Q) hn
        have hs : ∑ i : Fin n, (c i.succ : PowerSeries K) * v (j + (i.val + 1)) ∈
            positiveSpan b (by omega) (v j) := by
          apply Submodule.sum_mem
          intro i _
          apply (positiveSpan b _ (v j)).smul_mem (c i.succ)
          exact Submodule.subset_span ⟨i.val, hiter j (i.val + 1)⟩
        convert (positiveSpan b _ (v j)).neg_mem hs using 1
        simp only [Polynomial.coe_neg, sub_neg_eq_add]
        linear_combination h
      rw [hc0, Polynomial.coe_zero, zero_mul, zero_add] at h
      have hh := ih (j + 1) (fun i ↦ c i.succ) Q
        (by simpa [← Nat.add_assoc, Nat.add_right_comm] using h)
      exact ⟨hh.1, Fin.cases hc0 hh.2⟩
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let n := s.sup (fun o ↦ o.elim 0 Nat.succ)
  let f (x : s) : Option (Fin n) := match x with
    | ⟨none, _⟩ => none
    | ⟨some j, hj⟩ =>
      some ⟨j, Finset.le_sup (f := fun o : Option ℕ ↦ o.elim 0 Nat.succ) hj⟩
  have hf (x : s) : (f x).map Fin.val = x.val := by obtain ⟨_ | k, _⟩ := x <;> rfl
  have hfi : Function.Injective f := fun x y h ↦ Subtype.ext
    ((hf x).symm.trans ((congrArg (Option.map Fin.val) h).trans (hf y)))
  have hv : LinearIndependent K[X] (fun o : Option (Fin n) ↦ o.elim 1 (fun i ↦ v i.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro c he i
    rw [Fintype.sum_option] at he
    change (c none : PowerSeries K) * 1 + ∑ i, (c (some i) : PowerSeries K) * v i.val = 0 at he
    have hh := hfinite n 0 (fun i ↦ c (some i)) (c none) (by simpa using he)
    cases i with
    | none => exact hh.1
    | some i => exact hh.2 i
  convert hv.comp f hfi using 1
  funext x
  obtain ⟨_ | j, _⟩ := x <;> rfl

end RokickiConstant
