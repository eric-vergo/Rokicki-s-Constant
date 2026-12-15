/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftStitch
import research.GapHighBits

/-! # A critical-rate interval preserving every fixed congruence eventually -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open ErdosPrimeSeries
namespace LiftWheel

variable {M N : ℕ} (W : LiftWheel M N)

theorem good {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) {y : ℝ}
    (hy : HasSum (term (W.output d)) y) : wheelOutput M N (W.output d) y := by
  have ht (i) := W.bound hd i
  refine ⟨W.strict hd,?_,?_,?_,?_,hy,negligible_of_tiny W.tiny ?_,
    chargedRateLaw_proof _ _ W.tiny (W.block_structure d)⟩
  · intro i hi
    exact (W.early (hi.trans_le (W.stage 0).plan.late) d).1
  · exact fun i ↦ ⟨(ht i).1,(ht i).2.2.of_dvd (dvd_mul_right ..)⟩
  · intro m hm
    filter_upwards [W.idx_grows.eventually_ge_atTop m] with i hi
    exact (ht i).2.2.of_dvd (dvd_mul_of_dvd_right
      (Nat.dvd_factorial hm (hi.trans (Nat.le_succ _))) _)
  · intro ε he
    filter_upwards [W.tiny ε he,loglog_grows.eventually_ge_atTop 0] with i hi hl
    have hv : (W.output d i:ℝ) - primes i ≤ W.cap i := by
      rw [sub_le_iff_le_add,add_comm]
      exact_mod_cast (ht i).2.1
    exact (mul_le_mul_of_nonneg_right hv hl).trans hi
  exact fun i ↦ ⟨(ht i).1,(ht i).2.1⟩

theorem interval : ∃ a b : ℝ, a < b ∧ ∀ y ∈ Set.Icc a b,
    ∃ x, (∃ d : ℕ → ℕ, (∀ i, d i ≤ 1) ∧ x = W.output d) ∧ HasSum (term x) y := by
  apply intervalLaw_proof _ W.base W.amp
  · intro i
    rcases lt_or_ge i (W.cut 0) with h|h
    · rw [(W.early h (fun _ ↦ 0)).2.1]; omega
    have ht := (W.active i).cap_le (W.above_cut h)
    have hu := ((W.active i).near i).2.1
    unfold LiftPlan.cap at ht
    unfold base
    omega
  · intro i
    rcases lt_or_ge i (W.cut 0) with h|h
    · rw [(W.early h (fun _ ↦ 0)).2.2]; omega
    have hp := ((W.active i).start.trans (W.above_cut h)).trans (primes_mono.id_le i)
    rw [W.amplitude h]
    exact hp.trans (by omega)
  · exact W.amp_mono
  · exact ⟨W.cut 0, by rw [W.amplitude le_rfl]; exact (W.active _).pos⟩
  · intro d hd
    refine ⟨W.output d,⟨d,hd,rfl⟩,?_,frequently_atTop.mpr fun n ↦
      ⟨W.cut n,W.cut_mono.id_le _,W.at_cut d n⟩⟩
    intro i
    rcases lt_or_ge i (W.cut 0) with h|h
    · rw [(W.early h d).1]; omega
    have ht : W.cap i ≤ primes i := (W.active i).cap_le (W.above_cut h)
    have := (W.bound hd i).2.1
    omega

end LiftWheel

theorem wheelIntervalLaw_proof : wheelIntervalLaw := by
  intro M N hm
  obtain ⟨W⟩ := wheel_exists M N hm
  obtain ⟨a,b,hab,hs⟩ := W.interval
  refine ⟨a,b,hab,fun y hy ↦ ?_⟩
  obtain ⟨_,⟨d,hd,rfl⟩,ht⟩ := hs y hy
  exact ⟨_, W.good hd ht⟩

theorem wheelRationalLaw_proof : wheelRationalLaw := by
  intro M K N hm
  obtain ⟨a,b,hab,hs⟩ := wheelIntervalLaw_proof (M*4*2^K) (N+1) (by positivity)
  have ha : primeSeries ≤ a := by
    obtain ⟨_,_,_,hv,_,_,ht,_⟩ := hs a ⟨le_rfl,hab.le⟩
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hv i).1) (by positivity)) ht.summable).trans_eq ht.tsum_eq
  obtain ⟨q,hq,hnd⟩ := exists_rat_off_grid hab primeSeries
  obtain ⟨x,hx,hp,hv,he,hg,hy,ht,hr⟩ := hs q ⟨hq.1.le,hq.2.le⟩
  have hf (i) : x i ≡ primes i [MOD 4] :=
    (hv i).2.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hu : agrees x := fun k ↦ he (2^k) (by positivity)
  refine ⟨q,x,⟨hx,hp,fun i ↦ ⟨(hv i).1,(hv i).2.of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)⟩,he,hg,hy,ht,hr⟩,
    (hp 0 (by omega)).trans Nat.nth_prime_zero_eq_two,ha.trans_lt hq.1,hnd,hf,reading_eq hf,
    ?_,?_,(frequent_changes hu hy hnd).2,frequent_between hx (fun i ↦ (hv i).1)
      hy hnd (hr (log 2+1) (by linarith))⟩
  · intro j hj
    refine tsum_congr fun i ↦ ?_
    rw [bit_eq (x := x) (k := i) (j := j)
      ((hv (i+1)).2.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 hj) _))]
  · intro j
    obtain ⟨z,k,hk⟩ := coordinate_shift hu j
    refine ⟨k,z,?_⟩
    rw [hk,add_sub_cancel_left]
    field_simp

end RokickiConstant.GapModel
