/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAllBasesTargets
import research.MahlerFiniteDenominator
import research.MahlerRelations

/-!
# All-base Mahler independence by reduction at a prime dividing the radix
-/

open PowerSeries Filter Finset Topology
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant

/-- Over a prime field whose characteristic divides the radix, infinite linear kernel
rank excludes every rational-function linear relation between all dilations and one. -/
theorem linearIndependent_dilates_zmod {p b : ℕ} [Fact p.Prime] (hb : 2 ≤ b) (hpb : p ∣ b)
    {F : PowerSeries (ZMod p)}
    (hF : ¬ (Submodule.span (ZMod p) (radixKernel b fun n ↦ coeff n F)).FG) :
    LinearIndependent (RatFunc (ZMod p)) (fun i : Option ℕ ↦
      ((i.elim 1 (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) F) :
        PowerSeries (ZMod p)) : LaurentSeries (ZMod p))) :=
  linearIndependent_ratFunc_iff.mpr (linearIndependent_dilates_of_kernelRank hb
    (fun _ hD ↦ finiteMahlerDenominator Fact.out hpb hb hD) hF)

private noncomputable def intDilate (b : ℕ) (hb : b ≠ 0) (i : Option ℕ) : PowerSeries ℤ :=
  i.elim 1 (fun j ↦ expand (b ^ j) (pow_ne_zero _ hb) (mk fun n ↦ (rokickiCoeff n : ℤ)))

private theorem map_intDilate (L : Type*) [Field L] (b : ℕ) (hb : b ≠ 0) (i : Option ℕ) :
    map (Int.castRingHom L) (intDilate b hb i) =
      i.elim 1 (fun j ↦
        expand (b ^ j) (pow_ne_zero _ hb) (mk fun n ↦ (rokickiCoeff n : L))) := by
    cases i with
    | none => simp [intDilate]
    | some j =>
      simp only [intDilate, Option.elim_some, map_expand]
      congr 1
      ext n
      simp [coeff_map]

/-- The actual coefficient stream, including its zero constant term, admits no linear
Mahler equation of any order, in any base at least two, over any characteristic-zero
field. The two prime-distribution inputs are explicit. -/
theorem ShiuHypothesis.independentRokickiDilates (h : ShiuHypothesis 4)
    (hmean : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n)
      atTop (𝓝 (1 / 2))) (K : Type*) [Field K] [CharZero K] {b : ℕ} (hb : 2 ≤ b) :
    IndependentRokickiDilates K b (by omega) := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have hi := linearIndependent_dilates_zmod (F := mk fun n ↦ (rokickiCoeff n : ZMod p)) hb hpb
    (by simpa only [coeff_mk] using h.not_fg_radixKernel_rokickiCoeff (ZMod p) hmean hb)
  have hm := linearIndependent_ratFunc_of_zmod p K (intDilate b (by omega))
    (by simpa only [map_intDilate] using hi)
  unfold IndependentRokickiDilates
  convert hm using 1
  funext i
  rw [map_intDilate]
  cases i <;> simp

end RokickiConstant
