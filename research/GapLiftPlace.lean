/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSlots
import research.GapLiftAmplitude

/-! # Growth, strict increase and congruences after a switch -/

open Filter
namespace RokickiConstant.GapModel
namespace LiftWheel.Slots

variable {M N : ℕ} {W : LiftWheel M N} {a : ℕ → ℕ} (h : W.Slots a)
include h

lemma amp_le (i : ℕ) : a i ≤ W.amp i := by
  by_cases hi : a i = 0
  · simp [hi]
  exact (h.valid i hi).2.1.le

omit h in
private lemma amp_cap {i : ℕ} (hi : W.cut 0 ≤ i) : W.amp i ≤ W.cap i := by
  rw [W.amplitude hi]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^((W.active i).L i))).trans
    (Nat.le_add_left ..)

lemma summable : Summable (term a) := by
  apply summable_term
  intro i
  by_cases hi : a i = 0
  · simp [hi]
  have hc := (h.valid i hi).1
  exact (h.amp_le i).trans ((amp_cap hc).trans
    (((W.active i).cap_le (W.above_cut hc)).trans (by omega)))

lemma place {z : ℕ → ℕ} {i : ℕ} {s : ℕ → Bool} (hi : switched z a s i ≠ z i) :
    N ≤ i ∧ 3*W.cap i < step primes i ∧ switched z a s i ≤ z i + 2*W.cap i := by
  have hn : N ≤ W.cut 0 := (W.stage 0).plan.late
  have ht : sent a s i ≤ a i := sent_le ..
  by_cases hn' : a i = 0
  · cases i with
    | zero => exact (hi (by simp [switched,hn',prev])).elim
    | succ i =>
      have ha : a i ≠ 0 := fun he ↦ hi (by simp [switched,prev,hn',sent,he])
      have hv := h.valid i ha
      have hu : a i ≤ W.cap (i+1) := (h.amp_le i).trans ((W.amp_mono (Nat.le_succ i)).trans
        (amp_cap (hv.1.trans (Nat.le_succ i))))
      refine ⟨by omega,hv.2.2.2,?_⟩
      simp only [switched,prev]
      have := sent_le a s i
      omega
  · have hv := h.valid i hn'
    have hu := (h.amp_le i).trans (amp_cap hv.1)
    have he : prev (sent a s) i = 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have hz : a i = 0 := by
          by_contra he
          have := h.sparse i _ he hn' i.lt_succ_self
          omega
        simp [prev,sent,hz]
    refine ⟨hn.trans hv.1,hv.2.2.1,?_⟩
    rw [switched,he]; omega

lemma bound {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (s : ℕ → Bool) (i : ℕ) :
    primes i ≤ switched (W.output d) a s i ∧
      switched (W.output d) a s i ≤ primes i + 3*W.cap i := by
  obtain ⟨hl,hu,_⟩ := W.bound hd i
  constructor
  · unfold switched; omega
  by_cases he : switched (W.output d) a s i = W.output d i
  · omega
  have := (h.place he).2.2
  omega

lemma strict {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (s : ℕ → Bool) :
    StrictMono (switched (W.output d) a s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases he : switched (W.output d) a s i = W.output d i
  · rw [he]
    exact (W.strict hd (show i < i+1 by omega)).trans_le (by unfold switched; omega)
  refine lt_of_lt_of_le ?_ (h.bound hd s (i+1)).1
  have hg := (h.place he).2.1
  unfold step at hg
  have := (h.bound hd s i).2
  omega

lemma div_amp {i m : ℕ} (hi : m ∣ wheelMod M (W.idx i)) : m ∣ a i := by
  by_cases ha : a i = 0
  · simp [ha]
  obtain ⟨hc,he,_⟩ := h.valid i ha
  rwa [he,W.amplitude hc]

omit h in
lemma congr {z : ℕ → ℕ} (s : ℕ → Bool) {i m : ℕ} (ha : m ∣ a i) (hb : m ∣ a (i-1)) :
    switched z a s i ≡ z i [MOD m] := by
  have hs (j) (hj : m ∣ a j) : m ∣ sent a s j := by
    unfold sent; split <;> simp [hj]
  have hp : m ∣ prev (sent a s) i := by
    cases i with
    | zero => simp [prev]
    | succ i => exact hs i hb
  have hd := Nat.dvd_sub ha (hs i ha)
  simpa only [switched,add_zero] using
    ((Nat.ModEq.refl (z i)).add (Nat.modEq_zero_iff_dvd.mpr hd)).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp 2))

end LiftWheel.Slots

end RokickiConstant.GapModel
