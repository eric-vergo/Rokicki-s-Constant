/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceProducts

/-! # Positivity at every lag after averaging over copies -/

open Real Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

noncomputable def score (J : Finset ℕ) (D M m k : ℕ) : ℝ :=
  (∑ i ∈ range M, marked J (m+D*i) * marked J (m+(k+1)+D*i)) / M

noncomputable def tally (J : Finset ℕ) (D M H N : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ range M, ∑ j ∈ range M, offDiag (duplicate J D i j) H N t) / (M:ℝ)^2

theorem score_bound (J : Finset ℕ) (D M m k : ℕ) :
    |score J D M m k| ≤ 1 := by
  by_cases hm : M = 0
  · simp [score,hm]
  rw [score, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul, abs_marked])

/-- Every lag contributes an average of squares with fixed physical weights. -/
theorem tally_eq (J : Finset ℕ) (D M H N : ℕ) (t : ℝ) :
    tally J D M H N t =
      ∑ k ∈ range N, t ^ (k+1) * ((∑ m ∈ range (N - (k+1)),
        (overlap H m (m+(k+1)) : ℝ) * score J D M m k ^ 2) / (H * (N : ℝ))) := by
  let F (k m i : ℕ) := marked J (m+D*i) * marked J (m+(k+1)+D*i)
  have e (k m i j : ℕ) : duplicate J D i j m * duplicate J D i j (m+(k+1)) =
      F k m i * F k m j := by unfold duplicate F; ring
  simp only [tally, offDiag, e, score, sq (∑ _i ∈ range M, _),
    sum_div, mul_div_assoc, mul_sum, sum_mul]
  rw [sum_comm (s := range M) (t := range M)]
  simp only [sum_comm (s := range M) (t := range N)]
  apply sum_congr rfl
  intro k _
  simp only [sum_comm (s := range M) (t := range (N - (k+1)))]
  apply sum_congr rfl
  intro m _
  unfold F
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The square at lag one survives after discarding every larger lag. -/
theorem first_le (J : Finset ℕ) (D M H N : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : 0 < N) :
    t * ((∑ m ∈ range (N-1), (overlap H m (m+1) : ℝ) * score J D M m 0 ^ 2) /
      (H * (N : ℝ))) ≤ tally J D M H N t := by
  rw [tally_eq]
  simpa only [zero_add, pow_one] using
    (single_le_sum (f := fun k : ℕ ↦ t ^ (k+1) * ((∑ m ∈ range (N - (k+1)),
      (overlap H m (m+(k+1)) : ℝ) * score J D M m k ^ 2) / (H * (N : ℝ))))
      (fun _ _ ↦ by positivity) (mem_range.mpr hn))

theorem tally_le (J : Finset ℕ) {D M H N : ℕ} {t C ε : ℝ} (hm : 0 < M) (he : 0 ≤ ε)
    (hd : offDiag (fun _ ↦ 1) H N t ≤ C)
    (hu : ∀ i ∈ range M, ∀ j ∈ range M, i ≠ j → offDiag (duplicate J D i j) H N t ≤ ε) :
    tally J D M H N t ≤ C / M + ε := by
  have h (i) (hi : i ∈ range M) (j) (hj : j ∈ range M) :
      offDiag (duplicate J D i j) H N t ≤ (if j = i then C else 0) + ε := by
    split
    · rename_i hij
      subst j
      have e : duplicate J D i i = fun _ ↦ 1 := by
        funext m
        rw [duplicate, ← sq, ← sq_abs, abs_marked, one_pow]
      rw [e]
      linarith
    · rename_i hij
      rw [zero_add]
      exact hu i hi j hj (Ne.symm hij)
  have ha := sum_le_sum (s := range M) fun i hi ↦ sum_le_sum (s := range M) (h i hi)
  simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, card_range] at ha
  have hsum : (∑ i ∈ range M, if i ∈ range M then C else 0) = M*C := by
    rw [sum_congr rfl (fun i hi ↦ ite_eq_left hi)]
    simp
  rw [hsum] at ha
  rw [tally, div_le_iff₀ (by positivity)]
  refine ha.trans_eq ?_
  field_simp

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.first_le
#print axioms RokickiConstant.DampedRace.tally_le
