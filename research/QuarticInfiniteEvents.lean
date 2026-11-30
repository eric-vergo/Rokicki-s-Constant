/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticCoincidence
import research.RelativePrimeDensity

/-! # Infinite unions of quartic coincidence events -/

set_option maxHeartbeats 1000000

open Filter Finset
open scoped Topology

namespace RokickiConstant.QuarticNonresidue

theorem density_or {A B : ℕ → Prop} {a b : ℝ}
    (h : ∀ P, A P → B P → False) (ha : HasDensity A a) (hb : HasDensity B b) :
    HasDensity (fun P ↦ A P ∨ B P) (a+b) :=
  RelativePrimeDensity.density_or Eligible h ha hb

private def survives (N P : ℕ) := ∀ i : Fin N, HasStatus P (oddPrime i) .fourth

private theorem before {t P i : ℕ} (h : coincidenceAt t P) (hi : i < t) :
    HasStatus P (oddPrime i) .fourth := by
  simpa [show (⟨i, by omega⟩ : Fin (t+1)) ≠ Fin.last t from fun e ↦
    (Nat.ne_of_lt hi) (congrArg Fin.val e)] using h ⟨i, by omega⟩

private theorem exclusive {r t P : ℕ} (hr : coincidenceAt r P) (ht : coincidenceAt t P)
    (hlt : r < t) : False := by
  have hb := before ht hlt
  have he : HasStatus P (oddPrime r) .nonsquare := by simpa using hr (Fin.last r)
  obtain ⟨a, ha⟩ := hb.2
  exact he.2 ⟨a^2, by simpa [← pow_mul] using ha⟩

/-- Transfer disjoint rank events with a common vanishing bound for the untested tail. -/
theorem density_rank_union {atom survivor : ℕ → ℕ → Prop} {mass error : ℕ → ℝ}
    (disj : ∀ {r t P}, atom r P → atom t P → r < t → False)
    (pending : ∀ {N t P}, N ≤ t → atom t P → survivor N P)
    (atoms : ∀ t, HasDensity (atom t) (mass t))
    (tails : ∀ N, HasDensity (survivor N) (error N))
    (lim : Filter.Tendsto error atTop (𝓝 0))
    (positive : ∀ t, 0 ≤ mass t) (summable : Summable mass)
    (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ ∃ t, A t ∧ atom t P) (∑' t, if A t then mass t else 0) :=
  RelativePrimeDensity.density_rank_union Eligible (@disj) (@pending) atoms tails lim positive summable A

/-- Conditional density of coincidences in an arbitrary set of odd-prime ranks. -/
theorem coincidence_density (h : FiniteSplittingLaw) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity (fun P ↦ ∃ t, A t ∧ coincidenceAt t P)
      (∑' t, if A t then (1/4 : ℝ)^t*(1/2) else 0) := by
  apply density_rank_union (atom := coincidenceAt) (mass := fun t ↦ (1/4 : ℝ)^t*(1/2)) (survivor := survives) (error := fun N ↦ (1/4 : ℝ)^N)
    (fun hr ht hlt ↦ exclusive hr ht hlt) (fun hN hc i ↦ before hc (i.isLt.trans_le hN))
    (coincidenceAt_density h)
  · intro N
    unfold survives
    simpa [HasDensity] using h N (fun _ ↦ .fourth)
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro t
    positivity
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right _

/-- The coincidence of the two first failures has conditional relative density two thirds. -/
theorem total_coincidence_density (h : FiniteSplittingLaw) :
    HasDensity (fun P ↦ ∃ t, coincidenceAt t P) (2/3) := by
  have H := coincidence_density h (fun _ ↦ True)
  simp only [true_and, ite_true, tsum_mul_right, tsum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)] at H
  convert H using 1
  norm_num

end RokickiConstant.QuarticNonresidue
