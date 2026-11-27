/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleColoring
import research.PrimeTupleCollisions
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Logarithmic lower bound for the squarefree part of the Selberg denominator -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Good squarefree summands, with the fixed bad primes removed. -/
noncomputable def roughDenominator (r M Z : ℕ) : ℝ :=
  ∑ n ∈ (harmonicSupport M Z).filter Squarefree, (r : ℝ) ^ n.primeFactors.card / n

/-- Finite logarithmic lower bound with explicit level and constant. -/
def logarithmicDenominatorBound : Prop := ∀ (r M B Y N : ℕ), 0 < M → 0 < B →
    2 * r ^ 2 ≤ B → (∀ p : ℕ, p.Prime → p ≤ B → p ∣ M) → M * N ≤ Y →
    (Real.log (N + 1 : ℕ) / M) ^ r / 2 ≤ roughDenominator r M (Y ^ r)

private theorem finite_ordered {r n : ℕ} (hn : Squarefree n) :
    Finite (OrderedFactorizations r n) := by
  let f (a : OrderedFactorizations r n) (i : Fin r) : Fin (n + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le (Nat.le_of_dvd hn.ne_zero.bot_lt ((dvd_prod_of_mem a.val (mem_univ i)).trans (dvd_of_eq a.property.2)))⟩
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

private theorem squarefreeMass_le (r M Y : ℕ) :
    ∑ t ∈ (Fintype.piFinset fun _ : Fin r ↦ harmonicSupport M Y).filter
        (fun t ↦ Squarefree (∏ i, t i)), (∏ i, (t i : ℝ)⁻¹) ≤ roughDenominator r M (Y ^ r) := by
  classical
  let U := (harmonicSupport M (Y ^ r)).filter Squarefree
  let V := (Fintype.piFinset fun _ : Fin r ↦ harmonicSupport M Y).filter
    (fun t ↦ Squarefree (∏ i, t i))
  let f := fun t : Fin r → ℕ ↦ ∏ i, t i
  have coord (t) (ht : t ∈ V) (i : Fin r) := mem_filter.mp
    (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i)
  have hmaps : ∀ t ∈ V, f t ∈ U := by
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, (mem_filter.mp ht).2⟩
    · change 0 < ∏ i, t i
      exact Finset.prod_pos fun i _ ↦ (mem_Icc.mp (coord t ht i).1).1
    · simpa [f] using Finset.prod_le_pow_card univ t Y (fun i _ ↦ (mem_Icc.mp (coord t ht i).1).2)
    · exact Nat.coprime_prod_left_iff.mpr fun i _ ↦ (coord t ht i).2
  have hcard (n) (hn : n ∈ U) :
      (V.filter (f · = n)).card ≤ r ^ n.primeFactors.card := by
    have H := (mem_filter.mp hn).2
    have : Finite (OrderedFactorizations r n) := finite_ordered H
    let embed (t : V.filter (f · = n)) : OrderedFactorizations r n :=
      ⟨t.val, fun i ↦ (mem_Icc.mp (coord _ (mem_filter.mp t.property).1 i).1).1,
        (mem_filter.mp t.property).2⟩
    have inj : Function.Injective embed := fun a b h ↦ Subtype.ext (congrArg (fun c : OrderedFactorizations r n ↦ c.val) h)
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective embed inj).trans
      (squarefreeFactorizationBound_proof r n H)
  change (∑ t ∈ V, ∏ i, (t i : ℝ)⁻¹) ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro n hn
  calc
    _ = ∑ t ∈ V.filter (f · = n), (n : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro t ht
      rw [← (mem_filter.mp ht).2]
      simp [f, Finset.prod_inv_distrib]
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard n hn

theorem logarithmicDenominatorBound_proof : logarithmicDenominatorBound := by
  intro r M B Y N hM hB hr hsmall hY
  apply le_trans _ ((squarefreeMassLower_proof r M B Y hB hr hsmall).trans
    (squarefreeMass_le r M Y))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
    ((log_le_mul_reciprocalMass hM hY).trans_eq (mul_comm ..))

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.logarithmicDenominatorBound_proof
