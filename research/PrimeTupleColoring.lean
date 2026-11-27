/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.SetTheory.Cardinal.Finite

/-! # Ordered factorizations of a squarefree integer -/

open Finset

namespace RokickiConstant.PrimeTupleSelberg

/-- The ordered positive factors of (n), including factors equal to one. -/
def OrderedFactorizations (r n : ℕ) :=
  {a : Fin r → ℕ // (∀ i, 0 < a i) ∧ ∏ i, a i = n}

/-- The number of ordered factorizations is at most the number of assignments of
the distinct prime divisors to the factor positions. -/
def squarefreeFactorizationBound : Prop :=
  ∀ r n : ℕ, Squarefree n → Nat.card (OrderedFactorizations r n) ≤ r ^ n.primeFactors.card

/-- Every prime of a squarefree product divides exactly one coordinate. -/
private theorem existsUnique_factor_coordinate {r n p : ℕ} (hn : Squarefree n)
    (a : OrderedFactorizations r n) (hp : p.Prime) (hd : p ∣ n) :
    ∃! i, p ∣ a.val i := by
  classical
  have hsum : ∑ i, (a.val i).factorization p = n.factorization p := by
    rw [← Nat.factorization_prod_apply (fun i _ ↦ (a.property.1 i).ne'), a.property.2]
  have hpos := hp.factorization_pos_of_dvd hn.ne_zero hd
  have hex : ∃ i, p ∣ a.val i := by
    by_contra! hnone
    have hz : ∑ i, (a.val i).factorization p = 0 :=
      sum_eq_zero fun i _ ↦ Nat.factorization_eq_zero_of_not_dvd (hnone i)
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  have hle :
      ∑ k ∈ ({j, i} : Finset (Fin r)), (a.val k).factorization p ≤
        ∑ k, (a.val k).factorization p :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hne, hsum] at hle
  have hfi := hp.factorization_pos_of_dvd (a.property.1 i).ne' hi
  have hfj := hp.factorization_pos_of_dvd (a.property.1 j).ne' hj
  have hbound := hn.natFactorization_le_one p
  omega

/-- Colour each prime by the coordinate it divides. A squarefree coordinate is
recovered from its set of prime divisors, so this map is injective. -/
theorem squarefreeFactorizationBound_proof : squarefreeFactorizationBound := by
  classical
  intro r n hn
  have hcoordinate (a : OrderedFactorizations r n) (p : n.primeFactors) :
      ∃! i, p.val ∣ a.val i :=
    existsUnique_factor_coordinate hn a (Nat.mem_primeFactors.mp p.property).1
      (Nat.mem_primeFactors.mp p.property).2.1
  let colour (a : OrderedFactorizations r n) (p : n.primeFactors) : Fin r :=
    (hcoordinate a p).choose
  have hdvd (a : OrderedFactorizations r n) (i : Fin r) : a.val i ∣ n := by
    exact (dvd_prod_of_mem a.val (mem_univ i)).trans (dvd_of_eq a.property.2)
  have hcolour (a : OrderedFactorizations r n) (p : n.primeFactors) (i : Fin r) :
      p.val ∣ a.val i ↔ i = colour a p :=
    ⟨(hcoordinate a p).choose_spec.2 i, fun hi ↦ hi ▸ (hcoordinate a p).choose_spec.1⟩
  have hinj : Function.Injective colour := by
    intro a b he
    apply Subtype.ext
    funext i
    apply (Nat.Squarefree.ext_iff (hn.squarefree_of_dvd (hdvd a i))
      (hn.squarefree_of_dvd (hdvd b i))).2
    intro p hp
    by_cases hpn : p ∣ n
    · let q : n.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne_zero⟩⟩
      rw [show p = q.val by rfl, hcolour a q i, hcolour b q i, congrFun he q]
    · exact iff_of_false (fun h ↦ hpn (h.trans (hdvd a i)))
        (fun h ↦ hpn (h.trans (hdvd b i)))
  calc
    Nat.card (OrderedFactorizations r n) ≤ Nat.card (n.primeFactors → Fin r) :=
      Nat.card_le_card_of_injective colour hinj
    _ = r ^ n.primeFactors.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.squarefreeFactorizationBound_proof
