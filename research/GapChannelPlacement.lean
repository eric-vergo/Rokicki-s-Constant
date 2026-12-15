/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelFrame

/-! # Placing every row of a frame without changing the prime prefix -/

open Filter
namespace RokickiConstant.GapModel
namespace Channel.Frame

variable {M N : ℕ} (F : Frame M N) (d : Code)

noncomputable def extra (i : ℕ) :=
  if F.start ≤ i then F.amp (F.index i) *
    pulse (F.stage (F.index i)) (fun k ↦ d k (F.index i)) (i-F.edge (F.index i))
  else 0

noncomputable def seq (i : ℕ) := F.R.W.base i + F.extra d i

lemma extra_at {i j : ℕ} (hi : i < width (F.stage j)) :
    F.extra d (F.edge j+i) = F.amp j * pulse (F.stage j) (fun k ↦ d k j) i := by
  rw [extra,ite_eq_left ((F.late j).trans (Nat.le_add_right ..)),F.index_eq hi,
    Nat.add_sub_cancel_left]

lemma extra_lt (i : ℕ) : F.extra d i < F.R.unit i := by
  unfold extra
  split
  · rename_i h
    exact ((Nat.mul_le_mul_left _ (pulse_le ..)).trans_lt (F.room _)).trans_le
      (Nat.le_of_dvd (F.R.unit_pos _) (F.R.unit_dvd (F.index_le h)))
  exact F.R.unit_pos _

lemma cap (i : ℕ) : F.R.unit i ≤ F.R.W.cap i := by
  unfold LiftWheel.cap LiftPlan.cap
  refine le_trans ?_ (Nat.le_add_left ..)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  rw [F.R.unit_eq]
  omega

lemma below (i : ℕ) : primes i ≤ F.seq d i :=
  (F.R.base_near i).1.trans (Nat.le_add_right ..)

lemma above_prime (i : ℕ) : F.seq d i ≤ primes i + 3*F.R.W.cap i := by
  have := (F.R.base_near i).2.1
  have := (F.extra_lt d i).trans_le (F.cap i)
  unfold seq
  omega

lemma early {i : ℕ} (hi : i < F.R.W.cut 0) : F.seq d i = primes i := by
  have hh : ¬ F.start ≤ i := fun h ↦ hi.not_ge (F.above h)
  simp [seq,extra,hh,(F.R.W.early hi (fun _ ↦ 0)).2.1]

lemma strict : StrictMono (F.seq d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i (F.R.W.cut 0) with h|h
  · rw [F.early d h]
    exact (primes_mono i.lt_succ_self).trans_le (F.below d _)
  have := F.R.base_room h
  have := F.extra_lt d i
  unfold seq
  omega

lemma aligned (i : ℕ) : F.seq d i ≡ primes i [MOD M] := by
  have h : M ∣ F.extra d i := by unfold extra; split <;> simp [amp,wheelMod,mul_assoc]
  simpa only [seq,add_zero] using ((F.R.base_near i).2.2.of_dvd
    (show M ∣ F.R.unit i from dvd_mul_right ..)).add (Nat.modEq_zero_iff_dvd.mpr h)

lemma stable : Box.stable (F.seq d) := by
  intro m hm
  filter_upwards [F.R.W.idx_grows.eventually_ge_atTop m,
    (F.grows.comp F.index_grows).eventually_ge_atTop m] with i hi hj
  have hh : m ∣ F.amp (F.index i) :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hm (hj.trans (Nat.le_succ _))) _
  have hu : m ∣ F.R.unit i :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hm (hi.trans (Nat.le_succ _))) _
  have h : m ∣ F.extra d i := by
    unfold extra
    split
    · exact dvd_mul_of_dvd_left hh _
    exact dvd_zero _
  simpa only [seq,add_zero] using ((F.R.base_near i).2.2.of_dvd hu).add
    (Nat.modEq_zero_iff_dvd.mpr h)

lemma summable {b : ℕ} (hb : 2 ≤ b) : Summable (Box.entry b (F.seq d)) := by
  have hu : Summable (Box.entry b (F.extra d)) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by unfold Box.entry; positivity) ?_ (Box.prime_sum hb)
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    rcases lt_or_ge i F.start with h|h
    · simp [extra,h.not_ge]
    exact ((F.extra_lt d i).le.trans (F.cap i)).trans
      ((F.R.W.active i).cap_le (F.R.W.above_cut (F.above h)))
  convert (F.R.base_sum hb).add hu using 1
  funext i
  simp [Box.entry,seq,add_div]

end Channel.Frame

end RokickiConstant.GapModel
