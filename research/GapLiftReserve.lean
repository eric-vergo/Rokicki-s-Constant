/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftPlace
import research.GapLiftResponse

/-! # One fixed reserve for the whole binary interval -/

open Filter Finset Real
namespace RokickiConstant.GapModel

namespace LiftWheel.Slots

variable {M N : ℕ} {W : LiftWheel M N} {a : ℕ → ℕ} (h : W.Slots a)
include h

lemma edit_bound (z : ℕ → ℕ) (s : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    edits (switched z a s) primes n ≤ edits z primes n + 2 := by
  let S := fun k ↦ (Ico n (2*n)).filter fun i ↦ a (i-k) ≠ 0
  have hc (k : ℕ) (hk : k ≤ 1) : (S k).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have := mem_Ico.mp hi
    have := mem_Ico.mp hj
    have := h.sparse _ _ hi' hj'
    have := h.sparse _ _ hj' hi'
    omega
  have hu : ((Ico n (2*n)).filter fun i ↦ switched z a s i ≠ primes i) ⊆
      ((Ico n (2*n)).filter fun i ↦ z i ≠ primes i) ∪ (S 0 ∪ S 1) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    by_cases hz : z i ≠ primes i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hz⟩)
    apply mem_union_right
    by_cases ha : a i ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ha⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hi,fun hd ↦ he ?_⟩)
    have hh : prev (sent a s) i = 0 := by cases i <;> simp_all only [prev,sent,Nat.add_sub_cancel,
      ite_self]
    simp [switched,hh,not_ne_iff.mp ha,not_ne_iff.mp hz]
  exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_union_le ..).trans (Nat.add_le_add (hc 0 (by decide)) (hc 1 le_rfl))) _))

lemma good {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (s : ℕ → Bool)
    {y : ℝ} (ht : HasSum (term (W.output d)) y) :
    wheelOutput M N (switched (W.output d) a s) (y + ∑' i, term a i) := by
  obtain ⟨_,hp,hm,hc,_,_,_,hr⟩ := W.good hd ht
  refine ⟨h.strict hd s,?_,?_,?_,?_,?_,negligible_of_tiny W.tiny_three (h.bound hd s),?_⟩
  · intro i hi
    by_cases he : switched (W.output d) a s i = W.output d i
    · exact he.trans (hp i hi)
    exact (hi.not_ge (h.place he).1).elim
  · intro i
    have hv (j) : M ∣ a j := h.div_amp (dvd_mul_right ..)
    exact ⟨(h.bound hd s i).1,(congr s (hv i) (hv _)).trans (hm i).2⟩
  · intro m hm'
    obtain ⟨L,hL⟩ := eventually_atTop.mp (W.idx_grows.eventually_ge_atTop m)
    have hv (j) (hj : L ≤ j) : m ∣ a j := h.div_amp (dvd_mul_of_dvd_right
      (Nat.dvd_factorial hm' ((hL j hj).trans (Nat.le_succ _))) _)
    filter_upwards [hc m hm',eventually_gt_atTop L] with i hi hi'
    exact (congr s (hv i hi'.le) (hv _ (by omega))).trans hi
  · intro ε he
    filter_upwards [W.tiny_three ε he,loglog_grows.eventually_ge_atTop 0] with i hi hl
    refine (mul_le_mul_of_nonneg_right ?_ hl).trans hi
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast (h.bound hd s i).2
  · simpa only [ht.tsum_eq] using (responseLaw_proof _ _ ht.summable h.summable h.often).2 s
  · intro c hc'
    obtain ⟨c',hl,hu⟩ := exists_between hc'
    filter_upwards [hr c' hl, critical_budget 2 0 (c-c') (by linarith),
      loglog_grows.eventually_ge_atTop 0,eventually_gt_atTop 0] with n hn hb hy hp'
    have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (h.edit_bound (W.output d) s hp')) hy
    have hv := hb.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg n))
      (sub_nonneg.mpr hu.le))
    simp only [Nat.zero_mul,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat] at he hv
    linarith only [hn,he,hv]

end LiftWheel.Slots

theorem reserveLaw_proof : reserveLaw := by
  intro M N hm
  obtain ⟨W⟩ := wheel_exists M N hm
  obtain ⟨a,ha⟩ := W.slots
  obtain ⟨l,r,hl,ht⟩ := W.interval
  refine ⟨a,l,r,hl,ha.summable,ha.often,?_⟩
  intro y hy
  obtain ⟨_,⟨d,hd,rfl⟩,hs⟩ := ht y hy
  exact ⟨_,hs,fun s ↦ ha.good hd s hs⟩

end RokickiConstant.GapModel
