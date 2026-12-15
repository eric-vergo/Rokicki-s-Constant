/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets
import research.RootGridPrefix

/-! # The binary digits of a rational after its dyadic preperiod -/

open Filter
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

private theorem tail_digit (u : ℤ) (t q i : ℕ) :
    rootGridDigit u (2^t*q) (t+i) = rootGridDigit u q i := by
  unfold rootGridDigit
  rw [show t+i+1 = t+(i+1) by omega,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ)^t * 2^(i+1) * (u / ((2:ℝ)^t * q)) = 2^(i+1) * (u / (q:ℝ)) := by
    rw [← div_div,div_right_comm]
    field_simp
  rw [he]

theorem gridLaw_of_periodic (h : periodicLaw) : gridLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn P hp hP u t q ht hq hmod
  refine hn P hp hP _ (fun i ↦ by unfold rootGridDigit; omega) ?_
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (ht.trans hi)
  rw [Nat.add_assoc,tail_digit,tail_digit,rootGridPeriodLaw_proof u q P hq hp hmod]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.gridLaw_of_periodic
