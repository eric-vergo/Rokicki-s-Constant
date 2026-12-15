/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeSchedule

/-! # Paying for a long-to-short change of alphabet -/

namespace RokickiConstant.GapModel
namespace Box.Lattice.Schedule

variable {b c M N : ℕ} {A : Bases b c} (S : Schedule A M N) (d : S.scheme.Digits)

/-- The padding after a short gap is independent of the chosen code. -/
noncomputable def pad (i : ℕ) :=
  if S.R.W.cut 0 ≤ i ∧ step primes (i-1) ≤ 3*S.R.W.cap (i-1) then S.allowance i else 0

noncomputable def padded (i : ℕ) := S.R.W.base i + S.pad i

open Classical in
noncomputable def extra (i : ℕ) :=
  if h : ∃ j, S.last j = i then S.R.unit i * (d h.choose).val else 0

noncomputable def seq (i : ℕ) := S.padded i + S.extra d i

lemma extra_at (j : ℕ) : S.extra d (S.last j) = S.R.unit (S.last j)*(d j).val := by
  unfold extra
  split
  · rename_i h
    rw [S.last_mono.injective h.choose_spec]
  · rename_i h
    exact (h ⟨j,rfl⟩).elim

lemma extra_zero {i : ℕ} (hi : i ∉ Set.range S.last) : S.extra d i = 0 := by
  unfold extra
  split
  · contradiction
  · rfl

lemma extra_lt (j : ℕ) : S.extra d (S.last j) < S.allowance (S.last j) := by
  rw [S.extra_at]
  exact (Nat.mul_lt_mul_of_pos_left (d j).isLt (S.R.unit_pos _)).trans_le (S.capacity _)

lemma pad_le (i : ℕ) : S.pad i ≤ S.allowance i := by
  unfold pad
  split <;> omega

lemma lower (i : ℕ) : primes i ≤ S.seq d i :=
  ((S.R.base_near i).1.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

lemma upper (i : ℕ) : S.seq d i ≤ primes i + 3*S.R.W.cap i := by
  have := (S.R.base_near i).2.1
  have := S.pad_le i
  have := S.allowance_le i
  unfold seq padded
  by_cases h : i ∈ Set.range S.last
  · obtain ⟨j,rfl⟩ := h
    have := S.extra_lt d j
    omega
  rw [S.extra_zero d h]
  omega

lemma early {i : ℕ} (hi : i < S.R.W.cut 0) : S.seq d i = primes i := by
  have hn : i ∉ Set.range S.last := by
    rintro ⟨j,rfl⟩
    exact hi.not_ge (S.last_late j)
  simp [seq,S.extra_zero d hn,padded,pad,hi.not_ge,(S.R.W.early hi (fun _ ↦ 0)).2.1]

lemma congr (i : ℕ) : S.seq d i ≡ primes i [MOD S.R.unit i] := by
  have hd : S.R.unit i ∣ S.extra d i := by unfold extra; split <;> simp
  have hp : S.R.unit i ∣ S.pad i := by unfold pad; split <;> simp [allowance]
  simpa only [seq,padded,add_zero] using
    ((S.R.base_near i).2.2.add (Nat.modEq_zero_iff_dvd.mpr hp)).add
      (Nat.modEq_zero_iff_dvd.mpr hd)

lemma small_stop (j : ℕ) (hg : step primes (S.last j) ≤ 3*S.R.W.cap (S.last j)) :
    S.last j = S.edge j := by
  by_cases h : 3*S.R.W.cap (A.target (S.edge j)) < step primes (A.target (S.edge j))
  · have he : S.last j = A.target (S.edge j) := ite_eq_left h
    rw [he] at hg
    exact (h.not_ge hg).elim
  exact ite_eq_right h

/-- If the preceding block used several places then its endpoint gap
was large. Thus a high-cost retry starts without any inherited padding. -/
lemma fresh {j : ℕ} (he : S.last j = S.edge j) (hp : 1 < prior S.edge j) :
    S.pad (S.last j) = 0 := by
  cases j with
  | zero => simp [prior] at hp
  | succ j =>
    rw [prior,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,S.ends] at hp
    rw [he,S.ends,pad,Nat.add_sub_cancel]
    apply ite_eq_right
    intro h
    rw [S.small_stop j h.2] at hp
    omega

lemma strict : StrictMono (S.seq d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i (S.R.W.cut 0) with hi|hi
  · rw [S.early d hi]
    exact (primes_mono i.lt_succ_self).trans_le (S.lower d _)
  rcases lt_or_ge (3*S.R.W.cap i) (step primes i) with hg|hg
  · have := S.upper d i
    have := S.lower d (i+1)
    unfold step at hg
    omega
  have hh : S.pad (i+1) = S.allowance (i+1) := by
    rw [pad,Nat.add_sub_cancel,ite_eq_left ⟨by omega,hg⟩]
  have h₀ := S.R.base_room hi
  have h₁ : S.allowance i ≤ S.allowance (i+1) := S.allowance_mono i.lt_succ_self.le
  have h₂ := S.pad_le i
  have h₃ := Nat.mul_pos (by have := S.R.big; omega : 0 < A.factor) (S.R.unit_pos i)
  unfold seq padded
  by_cases h : i ∈ Set.range S.last
  · obtain ⟨j,rfl⟩ := h
    have he := S.small_stop j hg
    rcases le_or_gt (prior S.edge j) 1 with hp|hp
    · have hl : lengthAt S.edge j = 1 := by rw [lengthAt,S.ends,he,Nat.add_sub_cancel_left]
      have hu : S.extra d (S.last j) < A.factor*S.R.unit (S.last j) := by
        rw [S.extra_at,Nat.mul_comm A.factor]
        apply Nat.mul_lt_mul_of_pos_left _ (S.R.unit_pos _)
        exact (d j).isLt.trans_le ((A.period_le hp hl.le).trans (by rw [pow_one]; exact A.factor_ge))
      omega
    have := S.fresh he hp
    have := S.extra_lt d j
    omega
  rw [S.extra_zero d h]
  omega

end Box.Lattice.Schedule

end RokickiConstant.GapModel
