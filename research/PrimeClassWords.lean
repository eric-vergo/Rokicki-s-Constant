/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryShift
import research.PrimeClassWordTargets

/-! # From reduced-class estimates to all-prime readings -/

open Finset
open scoped Classical
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Binary

variable {q : ℕ} [NeZero q]

theorem partition_of_inputs (h : inputLaw q) : partitionWordLaw q := by
  intro w hw
  obtain ⟨hl,hb⟩ := h w
  refine ⟨wordLaw_of_inputs (hl hw) hb,fun z hz ↦ ?_⟩
  obtain ⟨j,hj⟩ := exists_forall_coprimePrime_add_eq (NeZero.ne q)
  refine wordLaw_of_tail (a := q) (b := j) ?_ (hl hw) hb
  intro i
  have hp := coprime_coprimePrime (NeZero.ne q) (j+i)
  rw [hj] at hp
  rw [hz _ hp, digits]
  apply congrArg w
  apply Units.ext
  rw [coe_coprimePrimeUnit, ZMod.coe_unitOfCoprime, hj]

/-- Multiplication by a unit of negative sign exchanges the two readings. -/
theorem balanced_reading {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    {f : ℂ → Fin 2} (hf : f 1 ≠ f (-1)) :
    balanced (fun u : (ZMod q)ˣ ↦ f (χ u.val)) := by
  obtain ⟨v,hv⟩ := MulChar.ne_one_iff.mp hχ
  have hu (u : (ZMod q)ˣ) : χ u.val = 1 ∨ χ u.val = -1 :=
    (hq _).resolve_left (u.isUnit.map χ).ne_zero
  have hv' := (hu v).resolve_left hv
  let g (u : (ZMod q)ˣ) := if f (χ u.val) = 1 then (-1:ℝ) else 1
  have hs : ∑ u, g u = ∑ u, -g u := by
    refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ ?_
    intro u
    change g u = -g (v*u)
    unfold g
    rw [Units.val_mul, map_mul, hv']
    rcases hu u with he | he <;> rw [he] <;> norm_num <;> split_ifs <;> norm_num <;> omega
  rw [sum_neg_distrib] at hs
  change ∑ u, g u = 0
  linarith

theorem balanced_rule {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hq : χ.IsQuadratic) :
    balanced (rule χ) :=
  balanced_reading hχ hq (f := fun x ↦ if x.re = 1 then 0 else 1) (by norm_num)

theorem quadratic_of_partition (h : partitionWordLaw q) : quadraticWordLaw q := by
  intro χ hχ hq
  have hr := balanced_rule hχ hq
  refine ⟨hr,(h _ hr).1, fun f hf ↦ ?_⟩
  refine (h _ (balanced_reading hχ hq hf)).2 _ ?_
  intro i hi
  rw [ZMod.coe_unitOfCoprime]

theorem legendre_of_quadratic {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (h : quadraticWordLaw ℓ) : legendreWordLaw ℓ := by
  have hh := h _ (Real.legendreChar_ne_one ℓ hℓ) (Real.isQuadratic_legendreChar ℓ)
  refine ⟨hh.2.2 (fun x ↦ if x = -1 then 1 else 0) (by norm_num), ?_⟩
  unfold Real.legendreConstant
  refine tsum_congr fun i ↦ ?_
  unfold legendreBits
  split <;> norm_num

#print partitionWordLaw
#print quadraticWordLaw
#print legendreWordLaw

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.partition_of_inputs
#print axioms RokickiConstant.PrimeClass.balanced_rule
#print axioms RokickiConstant.PrimeClass.quadratic_of_partition
#print axioms RokickiConstant.PrimeClass.legendre_of_quadratic
