/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftBase
import research.GapCodeSum

/-! # Variable binary blocks, with single-bit fallback at small gaps -/

open Filter Finset Real
namespace RokickiConstant.GapModel

structure LiftPlan (M N : ℕ) where
  pos : 0 < M
  A : ℕ
  B : ℕ
  late : N ≤ A
  start : M ≤ A
  z : ℕ → ℕ
  early : ∀ i ≤ A, z i = primes i
  near : ∀ i, primes i ≤ z i ∧ z i ≤ primes i + B ∧ z i ≡ primes i [MOD M]
  room : ∀ i ≥ A, z i + 2*M ≤ z (i+1)
  sparse : ∀ i, z (i+1) ≠ primes (i+1) → step primes i ≤ B
  L : ℕ → ℕ
  mono : Monotone L
  width : ∀ i, 0 < L i
  size : ∀ i ≥ A, ((B + M*2^(L i) : ℕ) : ℝ) ≤ log i

namespace LiftPlan
variable {M N : ℕ} (P : LiftPlan M N)

def cap (i : ℕ) := P.B + M*2^(P.L i)
def aim (i : ℕ) := i + P.L i - 1
noncomputable def stop (i : ℕ) :=
  if P.cap i < step primes (P.aim i) then P.aim i else i

theorem cap_mono : Monotone P.cap := fun _ _ h ↦ Nat.add_le_add_left
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (P.mono h))) _

theorem aim_strict : StrictMono P.aim := by
  intro i j hij
  have := P.width i
  have := P.mono hij.le
  unfold aim
  omega

theorem stops (i : ℕ) : i ≤ P.stop i ∧ P.stop i ≤ P.aim i := by
  have := P.width i
  unfold stop aim
  split <;> omega

noncomputable def edge : ℕ → ℕ
  | 0 => P.A
  | j+1 => P.stop (edge j) + 1

theorem rising : StrictMono P.edge := strictMono_nat_of_lt_succ fun j ↦ by
  conv_rhs => rw [edge]
  exact Nat.lt_succ_of_le (P.stops _).1

theorem late_edge (j : ℕ) : P.A ≤ P.edge j := P.rising.monotone (Nat.zero_le _)

noncomputable def endpoint (j : ℕ) := P.stop (P.edge j)
noncomputable def digits (j : ℕ) := P.edge (j+1) - P.edge j

theorem ends (j : ℕ) : P.edge (j+1) = P.endpoint j + 1 := rfl

theorem endpoint_strict : StrictMono P.endpoint := by
  intro j k h
  have := P.rising (Nat.succ_lt_succ h)
  rw [ends,ends] at this; omega

theorem inside {j k i : ℕ} (hi : i ∈ Ico (P.edge j) (P.edge (j+1)))
    (he : P.endpoint k = i) : j = k := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have := P.ends k
  have := P.rising.lt_iff_lt.mp (show P.edge j < P.edge (k+1) by omega)
  have := P.rising.le_iff_le.mp (show P.edge (k+1) ≤ P.edge (j+1) by omega)
  omega

noncomputable def value (d : ℕ → ℕ) (j : ℕ) :=
  M * code (P.digits j) (fun i ↦ d (P.edge j + i))

open Classical in
noncomputable def extra (d : ℕ → ℕ) (i : ℕ) :=
  if h : ∃ j, P.endpoint j = i then P.value d h.choose else 0

theorem extra_at (d : ℕ → ℕ) (j : ℕ) :
    P.extra d (P.endpoint j) = P.value d j := by
  unfold extra
  split
  · rename_i h
    rw [P.endpoint_strict.injective h.choose_spec]
  · rename_i h
    exact (h ⟨j,rfl⟩).elim

theorem extra_nonzero {d : ℕ → ℕ} {i : ℕ} (h : P.extra d i ≠ 0) :
    ∃ j, P.endpoint j = i := by
  unfold extra at h
  split at h <;> first | assumption | contradiction

theorem early_extra {d : ℕ → ℕ} {i : ℕ} (h : i < P.A) : P.extra d i = 0 := by
  by_contra he
  obtain ⟨j,hj⟩ := P.extra_nonzero he
  have := P.late_edge (j+1)
  have := P.ends j
  have := P.late_edge j
  have := P.rising (show j < j+1 by omega)
  omega

theorem local_sum (d : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ Ico (P.edge j) (P.edge (j+1)), term (P.extra d) i =
      ∑ i ∈ Ico (P.edge j) (P.edge (j+1)), term (fun n ↦ M * d n) i := by
  have h := P.rising (show j < j+1 by omega)
  have hu := P.ends j
  have he (x : ℕ → ℕ) : ∑ i ∈ Ico (P.edge j) (P.edge (j+1)), term x i =
      (code (P.digits j) (fun i ↦ x (P.edge j + i)) : ℝ) / 2^(P.edge (j+1)) := by
    simpa only [digits, Nat.add_sub_of_le h.le] using code_sum (P.edge j) (P.digits j) x
  rw [he,he,code_mul]
  have hf : code (P.digits j) (fun i ↦ P.extra d (P.edge j+i)) = P.value d j := by
    refine Eq.trans ?_ (code_last h (P.value d j))
    unfold code digits
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    dsimp only
    split
    · rename_i ht
      rw [show P.edge j+i = P.endpoint j by omega,extra_at]
    · rename_i ht
      have hz : P.extra d (P.edge j+i) = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := P.extra_nonzero hn
        have := P.inside (j := j) (mem_Ico.mpr (by omega)) hk
        subst k
        omega
      rw [hz]
  rw [hf]; rfl

end LiftPlan
end RokickiConstant.GapModel
