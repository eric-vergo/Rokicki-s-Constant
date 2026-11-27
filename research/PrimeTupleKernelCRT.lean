/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleKernel
import Mathlib.Data.ZMod.QuotientRing

/-! # Orthogonality on an actual integer interval by the Chinese remainder theorem -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- A squarefree family of periodic factors evaluated at a single integer. -/
noncomputable def integerKernel {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (u : ∀ i, ZMod (m i) → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  ∏ i ∈ s, u i n

/-- Actual correlations below X differ on the upper side from the diagonal
main term by at most one CRT period. -/
theorem integerKernel_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : Pairwise fun i j ↦ (m i).Coprime (m j))
    (u : ∀ i, ZMod (m i) → ℝ) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (h₁ : ∀ i, ∑ x, u i x = 0) (h₂ : ∀ i, ∑ x, u i x ^ 2 = m i * g i)
    (hu : ∀ i x, |u i x| ≤ 1) (s t : Finset ι) (X : ℕ) :
    ∑ n ∈ range X, integerKernel m u s n * integerKernel m u t n ≤
      (if s = t then (X : ℝ) * ∏ i ∈ s, g i else 0) + ∏ i, (m i : ℝ) := by
  classical
  let L := ∏ i, m i
  have hL : 0 < L := Finset.prod_pos fun i _ ↦ NeZero.pos _
  let : NeZero L := ⟨hL.ne'⟩
  let E : Fin L ≃ ∀ i, ZMod (m i) :=
    (ZMod.finEquiv L).toEquiv.trans (ZMod.prodEquivPi m hm).toEquiv
  let F (x : ∀ i, ZMod (m i)) := (∏ i ∈ s, u i (x i)) * ∏ i ∈ t, u i (x i)
  have hE (n : Fin L) (i : ι) : E n i = (n.val : ZMod (m i)) := by
    change (ZMod.prodEquivPi m hm ((ZMod.finEquiv L) n)) i = _
    rw [show (ZMod.finEquiv L) n = (n.val : ZMod L) by
      have helper (l : ℕ) [NeZero l] (v : Fin l) : (ZMod.finEquiv l) v = (v.val : ZMod l) := by
        cases l with
        | zero => exact Fin.elim0 v
        | succ l =>
          apply ZMod.val_injective
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt v.isLt]
          rfl
      exact helper L n]
    simp
  have hper (a : Finset ι) (n : ℕ) : integerKernel m u a (n + L) = integerKernel m u a n := by
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem m (mem_univ i)),
      add_zero]
  have habs (a : Finset ι) (n : ℕ) : |integerKernel m u a n| ≤ 1 := by
    rw [integerKernel, abs_prod]
    exact prod_le_one₀ (fun i hi ↦ abs_nonneg _) fun i hi ↦ hu i _
  have hmean : ∑ n ∈ range L, integerKernel m u s n * integerKernel m u t n =
      (L : ℝ) * (if s = t then ∏ i ∈ s, g i else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ n : Fin L, F (E n) := by
        apply sum_congr rfl
        intro n hn
        simp [F, integerKernel, hE]
      _ = ∑ x, F x := E.sum_comp F
      _ = _ := by
        have H := productKernel_orthogonality u g h₁ (fun i ↦ by simpa using h₂ i) s t
        simpa [F, L, mul_ite] using H
  have hub (n : ℕ) : integerKernel m u s n * integerKernel m u t n ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (habs t n)).trans (habs s n)
  have hc : 0 ≤ (if s = t then ∏ i ∈ s, g i else 0) := by
    split_ifs
    · exact prod_nonneg fun i _ ↦ hg i
    · exact le_rfl
  have H := sum_periodic_le_mean_add_period hL (fun n ↦ integerKernel m u s n * integerKernel m u t n)
    (fun n ↦ by rw [hper, hper]) hub _ hc hmean X
  simpa [L, mul_ite] using H

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.integerKernel_correlation
