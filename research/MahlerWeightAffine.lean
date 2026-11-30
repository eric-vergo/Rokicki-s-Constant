/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerWeightTargets
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Affine changes of the native Mahler weights -/

open PowerSeries
open scoped LaurentSeries RatFunc Polynomial

namespace RokickiConstant

/-- An independent family remains independent after scaling its non-distinguished vectors
by a fixed nonzero scalar and adding arbitrary multiples of its distinguished vector. -/
theorem independent_option_affine {ι R V : Type*} [Field R] [AddCommMonoid V] [Module R V]
    {x : V} {v : ι → V} (h : LinearIndependent R (fun i : Option ι ↦ i.elim x v))
    {c : R} (hc : c ≠ 0) (a : ι → R) :
    LinearIndependent R (fun i : Option ι ↦ i.elim x (fun j ↦ c • v j + a j • x)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let I := ↥s.eraseNone
  let f : Option I → Option ι := Option.map Subtype.val
  have hf : Function.Injective f := by
    intro u w he
    rcases u with _ | u <;> rcases w with _ | w
    · rfl
    · cases (show none = some w.val from he)
    · cases (show some u.val = none from he)
    · exact congrArg some (Subtype.ext (Option.some.inj he))
  have hv : LinearIndependent R (fun i : Option I ↦ i.elim x (fun j ↦ v j.val)) := by
    convert h.comp f hf using 1
    funext i
    cases i <;> rfl
  have hA : LinearIndependent R (fun i : Option I ↦
      i.elim x (fun j ↦ c • v j.val + a j.val • x)) := by
    rw [Fintype.linearIndependent_iffₛ]
    intro d d' hd
    let e (f : Option I → R) (i : Option I) := i.elim
      (f none + ∑ j : I, f (some j) * a j.val) (fun j ↦ f (some j) * c)
    have he (f : Option I → R) :
        (∑ i, e f i • i.elim x (fun j ↦ v j.val)) =
          ∑ i, f i • i.elim x (fun j ↦ c • v j.val + a j.val • x) := by
      rw [Fintype.sum_option, Fintype.sum_option]
      change (f none + ∑ j : I, f (some j) * a j.val) • x +
        ∑ j : I, (f (some j) * c) • v j.val =
        f none • x + ∑ j : I, f (some j) • (c • v j.val + a j.val • x)
      simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [add_smul, add_assoc, add_comm ((∑ j : I, f (some j) * a j.val) • x)]
    have hz := Fintype.linearIndependent_iffₛ.mp hv (e d) (e d') (by rw [he, he, hd])
    have hsome (i : I) : d (some i) = d' (some i) := mul_right_cancel₀ hc (hz (some i))
    rintro (_ | i)
    · have h0 := hz none
      simp only [e, Option.elim, hsome] at h0
      exact add_right_cancel h0
    · exact hsome i
  let g : s → Option I := fun i ↦ match i with
    | ⟨none, _⟩ => none
    | ⟨some j, hj⟩ => some ⟨j, Finset.mem_eraseNone.mpr hj⟩
  have hg (i : s) : f (g i) = i.val := by obtain ⟨_ | j, _⟩ := i <;> rfl
  have hginj : Function.Injective g := fun i j he ↦ Subtype.ext
    ((hg i).symm.trans ((congrArg f he).trans (hg j)))
  convert hA.comp g hginj using 1
  funext i
  obtain ⟨_ | j, _⟩ := i <;> rfl

private theorem expand_geometric_eq_ratFunc {K : Type*} [Field K] (d : ℕ) (hd : d ≠ 0) :
    ((expand d hd (X * mk (fun _ ↦ (1 : K))) : PowerSeries K) : LaurentSeries K) =
      (((RatFunc.X : RatFunc K) ^ d / (1 - RatFunc.X ^ d) : RatFunc K) : LaurentSeries K) := by
  have h : expand d hd (X * mk (fun _ ↦ (1 : K))) * (1 - (X : PowerSeries K) ^ d) = X ^ d := by
    have he := congrArg (expand d hd) (mk_one_mul_one_sub_eq_one K)
    simp only [map_mul, map_one, map_sub, expand_X] at he
    rw [map_mul, expand_X, mul_assoc]
    change (X : PowerSeries K) ^ d * (expand d hd (mk 1) * _) = _
    rw [he, mul_one]
  have h' := congrArg (HahnSeries.ofPowerSeries ℤ K) h
  rw [map_mul, map_sub, map_one, map_pow, HahnSeries.ofPowerSeries_X] at h'
  have hx : (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K) ^ d ≠ 0 :=
    pow_ne_zero _ (by simp)
  have hn : (1 : LaurentSeries K) - (HahnSeries.single (1 : ℤ) (1 : K)) ^ d ≠ 0 := by
    intro he
    rw [he, mul_zero] at h'
    exact hx h'.symm
  change _ = algebraMap (RatFunc K) (LaurentSeries K) ((RatFunc.X : RatFunc K) ^ d / _)
  rw [map_div₀, map_sub, map_one, map_pow]
  change _ = ((RatFunc.X : RatFunc K) : LaurentSeries K) ^ d /
    (1 - ((RatFunc.X : RatFunc K) : LaurentSeries K) ^ d)
  rw [RatFunc.coe_X]
  exact (eq_div_iff hn).mpr h'

/-- Scaling all weights by a nonzero constant and adding a uniform weight preserves
independence of their native dilations together with the constant series. -/
theorem IndependentNativeWeightDilates.affine {q : ℕ} [NeZero q] {K : Type*} [Field K]
    {b : ℕ} {hb : b ≠ 0} {w : (ZMod q)ˣ → K}
    (h : IndependentNativeWeightDilates K b hb w) {c : K} (hc : c ≠ 0) (a : K) :
    IndependentNativeWeightDilates K b hb (fun u ↦ c * w u + a) := by
  let S := algebraMap K (RatFunc K) c
  let T (j : ℕ) := algebraMap K (RatFunc K) a *
    ((RatFunc.X : RatFunc K) ^ (b ^ j) / (1 - RatFunc.X ^ (b ^ j)))
  have hS : S ≠ 0 := (map_ne_zero (algebraMap K (RatFunc K))).mpr hc
  let v (j : ℕ) := ((expand (b ^ j) (pow_ne_zero _ hb) (nativeWeightSeries w) :
    PowerSeries K) : LaurentSeries K)
  have h' := independent_option_affine (v := v) (x := (1 : LaurentSeries K)) h hS T
  unfold IndependentNativeWeightDilates
  convert h' using 1
  funext j
  cases j with
  | none => rfl
  | some j =>
    let G : PowerSeries K := X * mk (fun _ ↦ (1 : K))
    have he : nativeWeightSeries (fun u ↦ c * w u + a) =
        C c * nativeWeightSeries w + C a * G := by
      unfold nativeWeightSeries
      dsimp only [G]
      rw [mul_left_comm (C c) X, mul_left_comm (C a) X, ← mul_add]
      congr 1
      ext n
      simp [Function.comp_def]
    simp only [Option.elim, he, map_add, map_mul, expand_C, v]
    have hg : ((expand (b ^ j) (pow_ne_zero _ hb) G : PowerSeries K) : LaurentSeries K) =
        (((RatFunc.X : RatFunc K) ^ (b ^ j) / (1 - RatFunc.X ^ (b ^ j)) : RatFunc K) :
          LaurentSeries K) := expand_geometric_eq_ratFunc _ _
    rw [hg]
    simp only [PowerSeries.coe_C, Algebra.smul_def, T, S, mul_one, map_mul]
    have hC (z : K) : algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K (RatFunc K) z) =
        HahnSeries.C z := by
      rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
        ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]
      change (((Polynomial.C z : K[X]) : PowerSeries K) : LaurentSeries K) = _
      rw [Polynomial.coe_C, PowerSeries.coe_C]
    rw [hC, hC]

end RokickiConstant

#print axioms RokickiConstant.IndependentNativeWeightDilates.affine
