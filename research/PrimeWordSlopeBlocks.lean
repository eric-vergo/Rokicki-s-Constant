/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeSplice
import Mathlib.Tactic.Ring

/-! # Two periods with opposite unit scores and long agreement -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Slope
open Extremal

/-- Repeat a block of length p whose last b letters are ones. -/
def run (p b i : ℕ) : Fin 2 := if i%p < p-b then 0 else 1

/-- Repeat u complete runs followed by r zeros. -/
def second (p b u r i : ℕ) : Fin 2 :=
  prepend (u*p) (run p b) 0 (i % (u*p+r))

variable {a m p b u r : ℕ}

lemma run_period (p b : ℕ) : Function.Periodic (run p b) p :=
  fun i ↦ by simp [run]

lemma second_period (p b u r : ℕ) : Function.Periodic (second p b u r) (u*p+r) :=
  fun i ↦ by simp [second]

lemma run_zero {i : ℕ} (hi : i < p-b) : run p b i = 0 := by
  simp [run,Nat.mod_eq_of_lt (by omega : i < p),hi]

/-- The common prefix ends at the first one in the next run. Even
when the second block ends earlier, wrapping around supplies only zeros. -/
lemma agree (p b u r i : ℕ) (hi : i < u*p+(p-b)) :
    run p b i = second p b u r i := by
  by_cases h : i < u*p
  · unfold second
    rw [Nat.mod_eq_of_lt (by omega : i < u*p+r),prepend_head h]
  have e : run p b i = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [many (run_period p b)]
    exact run_zero (by omega)
  rw [e]
  unfold second
  by_cases hr : i < u*p+r
  · rw [Nat.mod_eq_of_lt hr]
    simp [prepend,h]
  have ht : i % (u*p+r) < p-b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hr)
    rw [Nat.add_mod_left]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  unfold prepend
  split
  · exact (run_zero ht).symm
  · rfl

lemma run_total (hb : b ≤ p) (h : a*p+1 = m*b) :
    total a m (run p b) p = -1 := by
  have h₀ : total a m (run p b) (p-b) = (p-b:ℕ)*(a:ℤ) := by
    rw [total]
    calc
      _ = ∑ _i ∈ range (p-b), (a:ℤ) := by
        apply sum_congr rfl
        intro i hi
        simp [slopeWeight,run_zero (mem_range.mp hi : i < p-b)]
      _ = _ := by simp
  have h₁ : (∑ i ∈ range b, slopeWeight a m (run p b) (p-b+i)) = b*((a:ℤ)-m) := by
    calc
      _ = ∑ _i ∈ range b, ((a:ℤ)-m) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        simp [slopeWeight,run,Nat.mod_eq_of_lt (by omega : p-b+i < p)]
      _ = _ := by simp [mul_sub]
  have hcut : total a m (run p b) (p-b+b) = -1 := by
    unfold total at h₀ ⊢
    rw [sum_range_add,h₀,h₁,Nat.cast_sub hb]
    have he : (a:ℤ)*p+1 = m*b := by exact_mod_cast h
    nlinarith only [he]
  rwa [Nat.sub_add_cancel hb] at hcut

lemma second_total (hb : b ≤ p) (h : a*p+1 = m*b) (hu : u+1 = a*r) :
    total a m (second p b u r) (u*p+r) = 1 := by
  have h₀ : total a m (0 : Stream) r = (r:ℤ)*a := by simp [total,slopeWeight]
  have h₁ : total a m (second p b u r) (u*p+r) =
      total a m (prepend (u*p) (run p b) 0) (u*p+r) :=
    total_eq fun _ hi ↦ by rw [second,Nat.mod_eq_of_lt hi]
  rw [h₁,total_prepend,manyTotal (run_period p b) (run_total hb h),h₀,mul_comm (r:ℤ)]
  have he : (u:ℤ)+1 = a*r := by exact_mod_cast hu
  omega

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Slope
