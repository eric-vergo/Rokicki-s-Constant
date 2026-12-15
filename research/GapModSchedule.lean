/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModBase

/-! # Binary block placement at arbitrary positive nondecreasing moduli -/

open Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod.Plan

variable {Q : ℕ → ℕ} {N : ℕ} {θ : ℝ} (P : Plan Q θ N)

noncomputable def aim (θ : ℝ) (i : ℕ) := i + width θ i - 1

lemma aim_ge (ht : θ < 1) (i : ℕ) : i ≤ aim θ i := by
  have := width_pos ht i
  unfold aim; omega

lemma aim_mono (ht : θ < 1) : StrictMono (aim θ) := by
  intro i j hij
  have := width_pos ht i
  have := width_mono ht hij.le
  unfold aim; omega

noncomputable def stop (i : ℕ) :=
  if P.H (aim θ i) < step primes (aim θ i) then aim θ i else i

lemma stops (i : ℕ) : i ≤ P.stop i ∧ P.stop i ≤ aim θ i := by
  have := aim_ge P.lt i
  unfold stop
  split <;> omega

noncomputable def edge : ℕ → ℕ
  | 0 => P.A
  | j+1 => P.stop (edge j) + 1

lemma rising : StrictMono P.edge := strictMono_nat_of_lt_succ fun j ↦
  Nat.lt_succ_of_le (P.stops (P.edge j)).1

noncomputable def last (j : ℕ) := P.stop (P.edge j)

lemma ends (j : ℕ) : P.edge (j+1) = P.last j + 1 := rfl

lemma last_mono : StrictMono P.last := by
  intro j k h
  exact Nat.lt_of_succ_lt_succ (P.rising (Nat.succ_lt_succ h))

lemma late (j : ℕ) : P.A ≤ P.last j :=
  le_trans (show P.A ≤ P.edge j from P.rising.monotone (Nat.zero_le _)) (P.stops _).1

noncomputable def len (j : ℕ) := P.edge (j+1)-P.edge j

lemma len_le (j : ℕ) : P.len j ≤ width θ (P.last j) := by
  have h : P.edge j ≤ P.last j ∧ P.last j ≤ aim θ (P.edge j) := P.stops _
  have := width_pos P.lt (P.edge j)
  have := width_mono P.lt h.1
  unfold aim at h
  rw [len,P.ends]
  omega

open Classical in
noncomputable def extra (d : ℕ → ℕ) (i : ℕ) :=
  if h : ∃ j, P.last j = i then Q i * d h.choose else 0

noncomputable def seq (d : ℕ → ℕ) (i : ℕ) := base Q P.A i + P.extra d i

def valid (d : ℕ → ℕ) := ∀ j, d j ≤ 2^P.len j

variable {d : ℕ → ℕ}

lemma extra_at (d : ℕ → ℕ) (j : ℕ) : P.extra d (P.last j) = Q (P.last j)*d j := by
  unfold extra
  split
  · rename_i h
    rw [P.last_mono.injective h.choose_spec]
  · rename_i h
    exact (h ⟨j,rfl⟩).elim

lemma extra_zero (d : ℕ → ℕ) {i : ℕ} (hi : i ∉ Set.range P.last) : P.extra d i = 0 := by
  unfold extra
  split
  · contradiction
  · rfl

lemma early (d : ℕ → ℕ) {i : ℕ} (hi : i < P.A) : P.seq d i = primes i := by
  have hn : i ∉ Set.range P.last := by
    rintro ⟨j,rfl⟩
    exact hi.not_ge (P.late j)
  rw [seq,P.extra_zero d hn,fixed Q hi.le,add_zero]

lemma lower (d : ℕ → ℕ) (i : ℕ) : primes i ≤ P.seq d i :=
  (baseline Q P.A i).1.trans (Nat.le_add_right ..)

lemma bound (hd : P.valid d) (i : ℕ) : P.seq d i ≤ primes i + P.H i := by
  rcases lt_or_ge i P.A with hi|hi
  · rw [P.early d hi]; omega
  refine le_trans (Nat.add_le_add_left ?_ _) (P.reserve i hi)
  by_cases hm : i ∈ Set.range P.last
  · obtain ⟨j,rfl⟩ := hm
    rw [P.extra_at]
    exact Nat.mul_le_mul_left _ ((hd j).trans (Nat.pow_le_pow_right (by decide) (P.len_le j)))
  rw [P.extra_zero d hm]
  omega

lemma congr (d : ℕ → ℕ) (i : ℕ) : P.seq d i ≡ primes i [MOD Q i] := by
  have hd : Q i ∣ P.extra d i := by unfold extra; split <;> simp
  simpa only [seq,add_zero] using (baseline Q P.A i).2.add (Nat.modEq_zero_iff_dvd.mpr hd)

lemma strict (hd : P.valid d) : StrictMono (P.seq d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i P.A with hi|hi
  · rw [P.early d hi]
    exact (primes_mono i.lt_succ_self).trans_le (P.lower d _)
  have hr (h : P.extra d i ≤ 2*Q i) : P.seq d i < P.seq d (i+1) := by
    have := apart P.hp hi
    have := P.hp i
    unfold seq
    omega
  by_cases h : i ∈ Set.range P.last
  · obtain ⟨j,rfl⟩ := h
    by_cases hg : P.H (aim θ (P.edge j)) < step primes (aim θ (P.edge j))
    · have he : P.last j = aim θ (P.edge j) := ite_eq_left hg
      rw [← he] at hg
      have := P.bound hd (P.last j)
      have := P.lower d (P.last j+1)
      unfold step at hg
      omega
    have he : P.last j = P.edge j := ite_eq_right hg
    have hl : P.len j = 1 := by rw [len,P.ends,he,Nat.add_sub_cancel_left]
    apply hr
    rw [P.extra_at,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by simpa only [hl,pow_one] using hd j)
  exact hr (by rw [P.extra_zero d h]; omega)

end MovingMod.Plan

end RokickiConstant.GapModel
