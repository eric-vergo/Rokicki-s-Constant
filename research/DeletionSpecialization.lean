/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionLeading

/-! # Nonvanishing of the specialized rational polynomials -/

open Filter Topology Polynomial Finset
namespace RokickiConstant.SparseDeletion

theorem affine_specialization {α : ℝ} (ha : Irrational α) {d : ℕ} {c : ℕ → ℕ → ℝ}
    {v : ℕ → ℝ} {x : ℕ → ℝ} {a : ℝ}
    (hc : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (v i))) (hd : v d ≠ 0)
    (hx : Tendsto x atTop (𝓝 a))
    (hr : ∀ n, ∃ r : ℚ, x n = 2^(n+1) * α + r)
    (hq : ∀ n i, ∃ q : ℚ, c n i = q) :
    ∀ᶠ n in atTop, ∃ P : ℚ[X], P.natDegree ≤ d ∧ aeval α P ≠ 0 ∧
      aeval α P = ∑ i ∈ range (d+1), c n i * x n ^ i := by
  obtain ⟨z, hz, he⟩ := second_root ha
  filter_upwards [unbounded_roots (sub_ne_zero.mpr hz) hc hd hx] with n hn
  obtain ⟨r, hr⟩ := hr n
  choose q hq using hq n
  let p : ℚ[X] := C (2^(n+1)) * X + C r
  let P := ∑ i ∈ range (d+1), C (q i) * p ^ i
  have hp : p.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans <| max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  refine ⟨P, natDegree_sum_le_of_forall_le _ _ ?_, ?_, ?_⟩
  · intro i hi
    exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i hp).trans
      (by simpa using Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro h
    apply hn
    rw [← he P h]
    have hx' : aeval z p = (x n : ℂ) + 2^(n+1) * (z - α) := by
      rw [hr]
      simp [p]
      ring
    simp only [P, map_sum, map_mul, aeval_C, map_pow, hx', hq]
    simp
  · have hx' : aeval α p = x n := by simp [p, hr]
    simp only [P, map_sum, map_mul, aeval_C, map_pow, hx', hq]
    simp

end RokickiConstant.SparseDeletion
