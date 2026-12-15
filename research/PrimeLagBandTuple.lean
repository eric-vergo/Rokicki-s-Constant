/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCoeffTargets
import research.PrimeLagBandOrient
import research.PrimeLagTestError

/-! # A divisor-tuple bound with arbitrary repetition -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {y k Q : ℕ} {d : Fin k → ℕ}

theorem member_mod {d : ℕ} (hd : d ∈ moduli y) :
    0 < d ∧ d ≤ y^42 ∧ Squarefree d ∧ d ∣ period (allPrimes y) := by
  obtain ⟨hs,hp⟩ := mem_filter.mp hd
  obtain ⟨h₁,h₂,h₃⟩ := sf_mem hs
  exact ⟨h₁,h₂,h₃,hp⟩

theorem common_dvd (hd : d ∈ tupleModuli y k) : commonModulus d ∣ period (allPrimes y) :=
  Finset.lcm_dvd fun i _ ↦ (member_mod (Fintype.mem_piFinset.mp hd i)).2.2.2

theorem common_mem (hq : (y^42)^k ≤ Q) (hd : d ∈ tupleModuli y k) :
    commonModulus d ∈ squarefreeRange Q := by
  have hs := (period_squarefree all_prime).squarefree_of_dvd (common_dvd hd)
  have h (i) := member_mod (Fintype.mem_piFinset.mp hd i)
  have hp : 0 < ∏ i, d i := prod_pos fun i _ ↦ (h i).1
  have ht : commonModulus d ∣ ∏ i, d i :=
    Finset.lcm_dvd fun i hi ↦ dvd_prod_of_mem d hi
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs.ne_zero.bot_lt,
    (Nat.le_of_dvd hp ht).trans (le_trans ?_ hq)⟩,hs⟩
  simpa using Finset.prod_le_prod (s := univ) (f := d) (g := fun _ ↦ y^42)
    (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ (h i).2.1)

theorem tuple_card (y k : ℕ) : (tupleModuli y k).card ≤ (y^42)^k := by
  have h : moduli y ⊆ Ioc 0 (y^42) :=
    fun _ hd ↦ mem_Ioc.mpr ⟨(member_mod hd).1,(member_mod hd).2.1⟩
  simpa [tupleModuli,Fintype.card_piFinset] using Nat.pow_le_pow_left (card_le_card h) k

theorem tupleCost_proof : tupleCost := by
  intro y k Q hq E he
  rw [← sum_fiberwise_of_maps_to (s := tupleModuli y k) (t := squarefreeRange Q)
    (g := commonModulus) (fun _ ↦ common_mem hq)]
  refine sum_le_sum fun m hm ↦ ?_
  let T := (tupleModuli y k).filter fun d ↦ commonModulus d = m
  have hs : T ⊆ Fintype.piFinset (fun _ : Fin k ↦ m.divisors) := by
    intro d hd
    exact Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
      ⟨(mem_filter.mp hd).2 ▸ dvd_common d i,(sf_mem hm).1.ne'⟩
  have hc : T.card ≤ (divisorsCount m)^k := by
    simpa [Fintype.card_piFinset,divisorsCount] using card_le_card hs
  refine le_trans (b := ∑ _ ∈ T, E m) (le_of_eq
    (sum_congr rfl fun d hd ↦ congrArg E (mem_filter.mp hd).2)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (he m)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.tupleCost_proof
