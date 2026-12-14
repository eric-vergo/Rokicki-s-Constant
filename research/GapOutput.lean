/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapGroupOutput

/-! # Combining all local group choices -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h}

theorem Output.congr {a b : ℕ} {d x y : ℕ → ℕ} (O : S.Output a b d x)
    (hxy : ∀ n ∈ Ico a b, x n = y n) : S.Output a b d y := by
  constructor
  · intro hi
    obtain ⟨t, ht, hu, he⟩ := O.isolated hi
    exact ⟨t, ht, hu, fun n hn ↦ (hxy n hn).symm.trans (he n hn)⟩
  · intro hi
    obtain ⟨t, ht, hu, he⟩ := O.packed hi
    exact ⟨t, ht, hu, fun n hn ↦ (hxy n hn).symm.trans (he n hn)⟩
  · refine Eq.trans ?_ O.weighted
    exact sum_congr rfl fun n hn ↦ by rw [term, term, hxy n hn]

namespace Partition

variable (P : S.Partition)

theorem edge_mono : StrictMono P.edge := strictMono_nat_of_lt_succ fun i ↦ (P.group i).pos

noncomputable def block (n : ℕ) : ℕ := Nat.findGreatest (fun i ↦ P.edge i ≤ n) n

theorem block_eq {i n : ℕ} (hn : n ∈ Ico (P.edge i) (P.edge (i+1))) : P.block n = i := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  have hb : P.edge (P.block n) ≤ n :=
    Nat.findGreatest_spec (P := fun j ↦ P.edge j ≤ n)
      ((P.edge_mono.id_le i).trans hl) hl
  exact le_antisymm (Nat.le_of_lt_succ (P.edge_mono.lt_iff_lt.mp (hb.trans_lt hu)))
    (Nat.le_findGreatest ((P.edge_mono.id_le i).trans hl) hl)

theorem mem_block {n : ℕ} (hn : S.cut 0 ≤ n) :
    n ∈ Ico (P.edge (P.block n)) (P.edge (P.block n + 1)) := by
  rw [← P.first] at hn
  refine mem_Ico.mpr ⟨Nat.findGreatest_spec (P := fun j ↦ P.edge j ≤ n) (Nat.zero_le _) hn, ?_⟩
  by_contra! hh
  exact (Nat.lt_succ_self _).not_ge (show P.block n + 1 ≤ P.block n from
    Nat.le_findGreatest ((P.edge_mono.id_le _).trans hh) hh)

theorem outputLaw_proof : outputLaw := by
  intro M N h S P d hd
  choose f hf using fun i ↦ (P.group i).exists_output d hd
  refine ⟨fun n ↦ if S.cut 0 ≤ n then f (P.block n) n else primes n, ?_, ?_⟩
  · intro n hn
    exact ite_eq_right (not_le.mpr hn)
  · intro i
    refine (hf i).congr fun n hn ↦ ?_
    rw [ite_eq_left ((P.group i).late.trans (mem_Ico.mp hn).1), P.block_eq hn]

end Partition
end RokickiConstant.GapModel.Schedule
