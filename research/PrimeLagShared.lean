/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagUnitTargets

/-! # The local reduced-residue factors for two shifted divisor tests -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

theorem prime_divisors {p : ℕ} (hp : p.Prime) : p.divisors = {1,p} := by
  ext d
  simp [Nat.mem_divisors,hp.ne_zero,Nat.dvd_prime hp]

@[simp] theorem ramanujan_one (a : ℕ) : ramanujan 1 a = 1 := by
  simp [ramanujan]

theorem ramanujan_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ramanujan p a = (if p ∣ a then (p:ℝ) else 0) - 1 := by
  rw [ramanujan,prime_divisors hp,sum_insert (by simpa using hp.ne_one.symm)]
  simp [Nat.div_self hp.pos,moebius_apply_prime hp]
  ring

@[simp] theorem atom_one (a : ℕ) : atom 1 a = 1 := by simp [atom]

theorem sharedPrimeLaw_proof : sharedPrimeLaw := by
  intro a b h hc p hp
  obtain ⟨h₁,h₂⟩ := hc p hp
  have hn : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  simp only [unitProduct,unitTerm,prime_divisors hp,sum_insert (show 1 ∉ ({p} : Finset ℕ) by
    simpa using hp.ne_one.symm),sum_singleton,jointDensity,atom_one,ramanujan_one]
  simp [atom,ramanujan_prime hp,moebius_apply_prime hp,hp.coprime_iff_not_dvd,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> by_cases hh : p ∣ h <;>
    simp [ha,hb,hh] at * <;> field_simp <;> ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.sharedPrimeLaw_proof
