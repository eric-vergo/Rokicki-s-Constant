/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapOutput

/-! # Real and virtual displacements agree in total at every group boundary -/

open Finset Filter
namespace RokickiConstant.GapModel.Schedule.Partition

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} (P : S.Partition)

noncomputable def baseline (n : ℕ) : ℕ :=
  if S.cut 0 ≤ n then S.lower (P.edge (P.block n)) n else primes n

theorem baseline_eq {i n : ℕ} (hn : n ∈ Ico (P.edge i) (P.edge (i+1))) :
    P.baseline n = S.lower (P.edge i) n := by
  rw [baseline, ite_eq_left ((P.group i).late.trans (mem_Ico.mp hn).1), P.block_eq hn]

theorem edge_sum {d x : ℕ → ℕ} (hx : ∀ n < S.cut 0, x n = primes n)
    (ho : ∀ i, S.Output (P.edge i) (P.edge (i+1)) d x) (j : ℕ) :
    ∑ n ∈ range (P.edge j), term x n =
      ∑ n ∈ range (P.edge j), term (fun k ↦ P.baseline k + S.amplitude k * d k) n := by
  induction j with
  | zero =>
    rw [P.first]
    refine sum_congr rfl fun n hn ↦ ?_
    have hl := mem_range.mp hn
    simp [term, hx n hl, baseline, amplitude, not_le.mpr hl]
  | succ j ih =>
    rw [← sum_range_add_sum_Ico _ (P.group j).pos.le,
      ← sum_range_add_sum_Ico (term (fun k ↦ P.baseline k + S.amplitude k * d k)) (P.group j).pos.le,
      ih, (ho j).weighted]
    refine congrArg (_ + ·) (sum_congr rfl fun n hn ↦ ?_)
    simp only [term, P.baseline_eq hn]

theorem often_sum {d x : ℕ → ℕ} (hx : ∀ n < S.cut 0, x n = primes n)
    (ho : ∀ i, S.Output (P.edge i) (P.edge (i+1)) d x) :
    ∃ᶠ n in atTop, ∑ k ∈ range n, term x k =
      ∑ k ∈ range n, term (fun i ↦ P.baseline i + S.amplitude i * d i) k :=
  frequently_atTop.mpr fun n ↦ ⟨P.edge n, P.edge_mono.id_le n, P.edge_sum hx ho n⟩

end RokickiConstant.GapModel.Schedule.Partition
