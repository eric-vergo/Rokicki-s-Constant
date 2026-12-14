/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapLocalBounds

/-! # Admissible displacements and exact binary realization on the partition -/

open Filter Finset
namespace RokickiConstant.GapModel.Schedule.Partition

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {P : S.Partition} {x : ℕ → ℕ}

theorem Candidate.pointwise (X : P.Candidate x) (n : ℕ) :
    primes n ≤ x n ∧ x n ≤ primes n + S.ceiling n ∧ x n ≡ primes n [MOD S.modulus n] := by
  by_cases hn : S.cut 0 ≤ n
  · obtain ⟨d, hd⟩ := X.output
    exact (P.group _).pointwise (hd _) (P.mem_block hn)
  · rw [X.early _ (not_le.mp hn)]
    exact ⟨le_rfl, Nat.le_add_right .., .refl _⟩

theorem Candidate.modEq (X : P.Candidate x) (n : ℕ) : x n ≡ primes n [MOD M] :=
  (X.pointwise n).2.2.of_dvd (dvd_mul_right ..)

theorem Candidate.eventually_modEq (X : P.Candidate x) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n in atTop, x n ≡ primes n [MOD m] := by
  filter_upwards [(S.grow.comp S.idx_atTop).eventually_ge_atTop m] with n hn
  exact (X.pointwise n).2.2.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial hm hn) M)

theorem baseline_bound (P : S.Partition) (n : ℕ) : P.baseline n ≤ 2 * primes n := by
  by_cases hn : S.cut 0 ≤ n
  · have hm := P.mem_block hn
    rw [P.baseline_eq hm]
    have ht := ((P.group _).lower_bound hm).2
    have hu := (S.ceiling_mono (mem_Ico.mp hm).1).trans (S.ceiling_prime n)
    omega
  rw [baseline, ite_eq_right hn]
  omega

theorem realizes_candidate (P : S.Partition) : realizes P.Candidate P.baseline S.amplitude := by
  intro d hd
  obtain ⟨x, hx, ho⟩ := outputLaw_proof P d hd
  have hX : P.Candidate x := ⟨hx, d, ho⟩
  refine ⟨x, hX, fun n ↦ ?_, P.often_sum hx ho⟩
  have ht := (hX.pointwise n).2.1
  have hu := S.ceiling_prime n
  omega

end RokickiConstant.GapModel.Schedule.Partition
