/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapEvents
import research.GapRealizes

/-! # Quantitative sparse edit count, uniform over all choices of the binary lifts -/

open Finset Filter
namespace RokickiConstant.GapModel.Schedule.Partition

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {P : S.Partition} {n q : ℕ} {x : ℕ → ℕ}

theorem Candidate.last (X : P.Candidate x) (hn : S.cut 0 ≤ n)
    (hq : q ∈ extended x n \ near (S.events n) (S.exponent n)) :
    q+1 = P.edge (P.block q+1) ∧
      P.edge (P.block q) + S.exponent n / 2 ≤ q+1 := by
  obtain ⟨hq, hh⟩ := mem_sdiff.mp hq
  obtain ⟨hu, he⟩ := mem_filter.mp hq
  have hm := P.mem_block (hn.trans (mem_Icc.mp hu).1)
  have G := P.group (P.block q)
  have hi : S.isolated (P.edge (P.block q)) :=
    of_not_not fun hi ↦ hh (G.near_event hn hm hu hi)
  obtain ⟨d, hd⟩ := X.output
  obtain ⟨t, _, _, ht⟩ := (hd _).isolated hi
  have he' : q+1 = P.edge (P.block q+1) := by
    by_contra hn'
    exact he (by rw [ht q hm, ite_eq_right hn', add_zero])
  refine ⟨he', ?_⟩
  rw [he', G.full hi]
  exact Nat.add_le_add_left (G.width_bound hm hu).1 _

theorem Candidate.count (X : P.Candidate x) (hn : S.cut 0 ≤ n) :
    S.exponent n * (extended x n).card ≤ 27*n := by
  let A := extended x n \ near (S.events n) (S.exponent n)
  have hj : 4 ≤ S.exponent n := S.J_min _
  have he := S.exponent_sq hn
  have hu := near_bound hj he (S.event_card hn)
  have ha : S.exponent n * A.card ≤ 9*n := by
    apply separated_bound hj he
    · intro i hi
      exact (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).2
    intro i hi j hj hij
    have h₁ := (X.last hn hi).1
    obtain ⟨h₂,ht⟩ := X.last hn hj
    have hb : P.block i + 1 ≤ P.block j := Nat.le_of_lt_succ
      (P.edge_mono.lt_iff_lt.mp (by rw [← h₁, ← h₂]; omega))
    have := P.edge_mono.monotone hb
    omega
  have hc : (extended x n).card ≤ A.card + (near (S.events n) (S.exponent n)).card := by
    refine (card_le_card (t := A ∪ near (S.events n) (S.exponent n)) ?_).trans (card_union_le ..)
    intro q hq
    by_cases h : q ∈ near (S.events n) (S.exponent n)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  have := Nat.mul_le_mul_left (S.exponent n) hc
  rw [mul_add] at this
  omega

theorem countLaw_proof : countLaw := by
  intro M N h S P
  refine ⟨81, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (S.cut 0)] with n hn x X
  have he := Nat.mul_le_mul_left (S.exponent n) (edit_cover x n)
  have h₁ : (edits x primes n + edits (step x) (step primes) n) * S.exponent n ≤ 81*n := by
    rw [mul_comm]
    refine he.trans ?_
    rw [mul_left_comm, show 81*n = 3*(27*n) by ring]
    exact Nat.mul_le_mul_left 3 (X.count hn)
  have h₂ : Real.log (S.ceiling n) ≤ S.exponent n := by
    rw [ceiling, ite_eq_left hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (by exact_mod_cast h₁)

end RokickiConstant.GapModel.Schedule.Partition
