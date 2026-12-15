/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxRoute
import research.GapBoxLattice
import research.GapLiftAmplitude

/-! # Converting the endpoint code to a strictly increasing sequence -/

namespace RokickiConstant.GapModel
namespace Box.Route

variable {B M N : ℕ} (R : Route B M N) (d : R.plan.Digits)

open Classical in
noncomputable def extra (i : ℕ) :=
  if h : ∃ j, R.last j = i then R.unit i * (d h.choose).val else 0

noncomputable def seq (i : ℕ) := R.W.base i + R.extra d i

lemma extra_at (j : ℕ) : R.extra d (R.last j) = R.unit (R.last j)*(d j).val := by
  unfold extra
  split
  · rename_i h
    rw [R.last_mono.injective h.choose_spec]
  · rename_i h
    exact (h ⟨j,rfl⟩).elim

lemma extra_zero {i : ℕ} (hi : i ∉ Set.range R.last) : R.extra d i = 0 := by
  unfold extra
  split
  · contradiction
  · rfl

lemma extra_lt (j : ℕ) : R.extra d (R.last j) < R.W.cap (R.last j) := by
  rw [R.extra_at]
  exact (Nat.mul_lt_mul_of_pos_left (d j).isLt (R.unit_pos _)).trans_le (R.capacity _)

lemma lower (i : ℕ) : primes i ≤ R.seq d i :=
  (R.base_near i).1.trans (Nat.le_add_right ..)

lemma upper (i : ℕ) : R.seq d i ≤ primes i + 2*R.W.cap i := by
  have hu := (R.base_near i).2.1
  unfold seq
  by_cases h : i ∈ Set.range R.last
  · obtain ⟨j,rfl⟩ := h
    have := R.extra_lt d j
    omega
  rw [R.extra_zero d h]
  omega

lemma early {i : ℕ} (hi : i < R.W.cut 0) : R.seq d i = primes i := by
  have hn : i ∉ Set.range R.last := by
    rintro ⟨j,rfl⟩
    exact hi.not_ge (R.last_late j)
  rw [seq,R.extra_zero d hn,add_zero]
  exact (R.W.early hi (fun _ ↦ 0)).2.1

lemma congr (i : ℕ) : R.seq d i ≡ primes i [MOD R.unit i] := by
  have hd : R.unit i ∣ R.extra d i := by
    unfold extra
    split <;> simp
  simpa only [seq,add_zero] using (R.base_near i).2.2.add (Nat.modEq_zero_iff_dvd.mpr hd)

lemma strict : StrictMono (R.seq d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i (R.W.cut 0) with hi|hi
  · rw [R.early d hi]
    exact (primes_mono i.lt_succ_self).trans_le (R.lower d _)
  have hr : R.extra d i < B * R.unit i → R.seq d i < R.seq d (i+1) := by
    intro he
    refine lt_of_lt_of_le (Nat.add_lt_add_left he (R.W.base i)) ?_
    exact (R.base_room hi).trans (Nat.le_add_right ..)
  by_cases h : i ∈ Set.range R.last
  · obtain ⟨j,rfl⟩ := h
    by_cases hg : 2*R.W.cap (aim B (R.edge j)) < step primes (aim B (R.edge j))
    · have he : R.last j = aim B (R.edge j) := ite_eq_left hg
      rw [← he] at hg
      refine lt_of_lt_of_le ?_ (R.lower d _)
      have := R.upper d (R.last j)
      unfold step at hg
      omega
    have he : R.last j = R.edge j := ite_eq_right hg
    have hl : R.plan.len j = 1 := by
      change R.edge (j+1) - R.edge j = 1
      rw [R.ends,he,Nat.add_sub_cancel_left]
    apply hr
    rw [R.extra_at,Nat.mul_comm B]
    apply Nat.mul_lt_mul_of_pos_left _ (R.unit_pos _)
    simpa only [hl,pow_one] using (d j).isLt
  apply hr
  rw [R.extra_zero d h]
  exact Nat.mul_pos (by have := R.big; omega) (R.unit_pos _)

lemma base_sum {b : ℕ} (hb : 2 ≤ b) : Summable (entry b R.W.base) := by
  apply Switch.base_summable _ (by exact_mod_cast hb : 2 ≤ (b:ℝ))
  apply summable_term
  intro i
  rcases lt_or_ge i (R.W.cut 0) with h|h
  · rw [(R.W.early h (fun _ ↦ 0)).2.1]
    omega
  have ht : R.W.cap i ≤ primes i := (R.W.active _).cap_le (R.W.above_cut h)
  have := (R.base_near i).2.1
  omega

lemma realize {b : ℕ} (hb : 2 ≤ b) :
    HasSum (entry b (R.seq d)) ((∑' i, entry b R.W.base i) + R.plan.value b d) := by
  have he : HasSum (entry b (R.extra d)) (R.plan.value b d) := by
    apply (R.last_mono.injective.hasSum_iff (fun i hi ↦ by simp [entry,R.extra_zero d hi])).mp
    have ht : entry b (R.extra d) ∘ R.last = R.plan.pulse b d := by
      funext j
      rw [Function.comp_apply,entry,R.extra_at]
      rfl
    rw [ht]
    exact (R.plan.summable_pulse hb d).hasSum
  convert (R.base_sum hb).hasSum.add he using 1
  funext i
  simp [entry,seq,add_div]

end Box.Route

end RokickiConstant.GapModel
