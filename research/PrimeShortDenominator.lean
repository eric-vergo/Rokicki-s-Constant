/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeDifferenceMass
import research.PrimeMovingTuple

/-! # A squarefree lower bound without a factorial loss -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

/-- A finite selection of labelled factorizations can charge each squarefree
integer at most once per colouring, even for a nonrectangular selection. -/
theorem factor_mass_le {r M Z : ℕ} (V : Finset (Fin r → ℕ))
    (hp : ∀ t ∈ V, ∀ i, 0 < t i)
    (hv : ∀ t ∈ V, ∏ i, t i ∈ (harmonicSupport M Z).filter Squarefree) :
    ∑ t ∈ V, ∏ i, (t i:ℝ)⁻¹ ≤ roughDenominator r M Z := by
  classical
  let f (t : Fin r → ℕ) := ∏ i, t i
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_le_sum fun n hn ↦ ?_
  have hs := (mem_filter.mp hn).2
  have : Finite (OrderedFactorizations r n) := by
    let encode (a : OrderedFactorizations r n) (j : Fin r) : Fin (n+1) :=
      ⟨a.val j, Nat.lt_succ_of_le (Nat.le_of_dvd hs.ne_zero.bot_lt
        ((dvd_prod_of_mem a.val (mem_univ j)).trans (dvd_of_eq a.property.2)))⟩
    exact Finite.of_injective encode fun _ _ h ↦
      Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))
  let F := V.filter (f · = n)
  let g (a : F) : OrderedFactorizations r n :=
    ⟨a.val,hp _ (mem_filter.mp a.property).1,(mem_filter.mp a.property).2⟩
  have hi : Function.Injective g := fun _ _ h ↦ Subtype.ext (congrArg (fun a : OrderedFactorizations r n ↦ a.val) h)
  have hb : F.card ≤ r^n.primeFactors.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      (Nat.card_le_card_of_injective g hi).trans (squarefreeFactorizationBound_proof r n hs)
  calc
    _ = ∑ _t ∈ F, (n:ℝ)⁻¹ := by
      refine sum_congr rfl fun t ht ↦ ?_
      rw [← (mem_filter.mp ht).2]
      simp [f,prod_inv_distrib]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

theorem short_denominator {r B D : ℕ} (Y : ℕ) (hB : 0 < B)
    (hr : 2*r^2 ≤ B) (hD : 0 < D) (hd : 2*D.primeFactors.card ≤ B) :
    (log ((Y:ℝ)+1)/(2*B))^r/2 ≤ roughDenominator r (B.factorial*D) (Y^r) := by
  let M := B.factorial*D
  have hs := squarefreeMassLower_proof r M B Y hB hr
    (fun p hp he ↦ dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos he) _)
  have hu : log ((Y:ℝ)+1)/(2*B) ≤ reciprocalMass (harmonicSupport M Y) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact differenceMassLaw_proof B D Y hB hD hd
  have hx := log_nonneg (show 1 ≤ (Y:ℝ)+1 by simp)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu r)
    (by norm_num : (0:ℝ) ≤ 2)).trans (hs.trans (factor_mass_le _ ?_ ?_))
  · intro t ht i
    exact (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp
      (mem_filter.mp ht).1 i)).1).1
  intro t ht
  have hw (i) := mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,(mem_filter.mp ht).2⟩
  · change 0 < ∏ i, t i
    exact prod_pos fun i _ ↦ (mem_Icc.mp (hw i).1).1
  · simpa using prod_le_pow_card univ t Y (fun i _ ↦ (mem_Icc.mp (hw i).1).2)
  · exact Nat.coprime_prod_left_iff.mpr fun i _ ↦ (hw i).2

end RokickiConstant.PrimeTupleSelberg
