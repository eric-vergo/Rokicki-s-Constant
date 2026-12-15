/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftBetween
import research.GapLiftCritical

/-! # Prime-valued changes have bounded displacement and occur rarely -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

theorem prime_edit_bound {x : ℕ → ℕ} {B : ℕ} (hb : 0 < B)
    (hx : ∀ i, x i ≠ primes i → (x i).Prime → primes (i+1) ≤ x i ∧ x i ≤ primes i+B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, primeEdits x n * log n ≤ C*n := by
  obtain ⟨C,hC,hs⟩ := retries
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1] with n hn hn'
  have hg : primeEdits x n ≤ shortCount B (3*n) := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,he,hp⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := hx i he hp
    have := mem_Ico.mp hh
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold step; omega⟩
  have ht := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn'.le)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) ht).trans
    ((hn B hb).trans_eq (by ring))

theorem LiftPlan.prime_change {M N : ℕ} (P : LiftPlan M N) {d : ℕ → ℕ}
    (hd : ∀ i, d i ≤ 1) (i : ℕ) (h : P.output d i ≠ primes i)
    (hp : (P.output d i).Prime) :
    primes (i+1) ≤ P.output d i ∧ P.output d i ≤ primes i + (P.B + M) := by
  have hl := ((P.properties hd).2.2.1 i).1
  have hle := next_prime_le (lt_of_le_of_ne hl (Ne.symm h)) hp
  exact ⟨hle,(liftAlternative_proof P d hd i).resolve_left hle.not_gt⟩

theorem compositeLiftLaw_proof : compositeLiftLaw := by
  intro M N hm
  obtain ⟨P,he⟩ := critical_plan (4*M) (N+1) (by positivity)
  obtain ⟨a,b,hab,ht⟩ := P.interval
  have ha : primeSeries ≤ a := by
    obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := ht a ⟨le_rfl,hab.le⟩
    have hh := (P.properties hv).2.2.1
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hh i).1) (by positivity)) hs.summable).trans_eq hs.tsum_eq
  obtain ⟨q,hq,hnd⟩ := exists_rat_off_grid hab primeSeries
  obtain ⟨_,⟨w,hw,rfl⟩,hs⟩ := ht q ⟨hq.1.le,hq.2.le⟩
  obtain ⟨hx,hp,hv,hg⟩ := P.properties hw
  let x := P.output w
  have hr (c : ℝ) (hc : log 2 < c) :
      ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n := by
    obtain ⟨d,hd,hc'⟩ := exists_between hc
    exact P.rate_of_budget hc' (by rw [he]; exact critical_budget)
      (by rw [he]; exact critical_lower hd) w
  have hi := frequent_between hx (fun i ↦ (hv i).1) hs hnd (hr (log 2+1) (by linarith))
  have hk := P.prime_change hw
  obtain ⟨C,hC,hc⟩ := prime_edit_bound (by positivity) hk
  exact ⟨q,x,P.B+4*M,C,hx,(hp 0 (by omega)).trans Nat.nth_prime_zero_eq_two,
    fun i hi ↦ hp i (by omega),hv,hg,hs,ha.trans_lt hq.1,hnd,
    reading_eq (fun n ↦ (hv n).2.of_dvd (dvd_mul_right ..)),hr,hi,hk,hC,hc⟩

end RokickiConstant.GapModel
