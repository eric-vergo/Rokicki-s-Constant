/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapLocalStep

/-! # Strict order and eventual agreement at every fixed bounded gap -/

open Filter Finset
namespace RokickiConstant.GapModel.Schedule.Partition

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {P : S.Partition} {x : ℕ → ℕ}

theorem Candidate.alternative (X : P.Candidate x) {n : ℕ} (hn : S.cut 0 ≤ n) :
    step x n = step primes n ∨
      S.B (S.idx n) < step primes n ∧ S.B (S.idx n) < step x n := by
  by_cases hg : step primes n ≤ 2*S.ceiling n
  · obtain ⟨d, hd⟩ := X.output
    let i := P.block n
    have hm := P.mem_block hn
    rcases (Nat.succ_le_of_lt (mem_Ico.mp hm).2).eq_or_lt with h'|h'
    · exact Or.inr ((P.group i).boundary (P.group (i+1)) (hd i) (hd (i+1)) h' hg)
    · exact Or.inl ((P.group i).small_inside (hd i) hm h' hg)
  · have hl := (threshold_lt_amplitude hn).trans_le (S.amplitude_bound n)
    have hu := (X.pointwise n).2.1
    have hv := (X.pointwise (n+1)).1
    right
    unfold step at *
    omega

theorem Candidate.strict (X : P.Candidate x) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases lt_or_ge n (S.cut 0) with hn|hn
  · rw [X.early n hn]
    exact (primes_mono (Nat.lt_succ_self n)).trans_le (X.pointwise _).1
  · have hg : 0 < step x n := by
      rcases X.alternative hn with he|⟨_,he⟩
      · rw [he]
        exact Nat.sub_pos_of_lt (primes_mono (Nat.lt_succ_self n))
      · exact Nat.zero_lt_of_lt he
    exact Nat.lt_of_sub_pos hg

theorem Candidate.pattern (X : P.Candidate x) (D : ℕ) :
    ∀ᶠ n in atTop, step x n ≤ D ∨ step primes n ≤ D → step x n = step primes n := by
  filter_upwards [eventually_ge_atTop (S.cut 0), (S.grow.comp S.idx_atTop).eventually_ge_atTop D]
    with n hn hd
  change D ≤ S.B (S.idx n) at hd
  rcases X.alternative hn with he|he <;> omega

theorem Candidate.model_of_sum (X : P.Candidate x) (y : ℝ) (hy : HasSum (term x) y) :
    model M N S.ceiling x y :=
  ⟨X.strict, fun n hn ↦ X.early n (hn.trans S.prefix_lt), X.modEq,
    fun n ↦ ⟨(X.pointwise n).1, (X.pointwise n).2.1⟩, X.eventually_modEq, hy⟩

theorem candidateLaw_proof : candidateLaw :=
  fun P ↦ ⟨P.realizes_candidate, fun _ X ↦ ⟨X.model_of_sum, X.pattern⟩⟩

end RokickiConstant.GapModel.Schedule.Partition
