/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCompositeTargets
import research.GapLiftScale

/-! # A last change before agreement is strictly between consecutive primes -/

open Filter Finset Real
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

theorem next_prime_le {i a : ℕ} (h : primes i < a) (ha : a.Prime) :
    primes (i+1) ≤ a := by
  have he : primes (Nat.count Nat.Prime a) = a := Nat.nth_count ha
  have hi : i < Nat.count Nat.Prime a :=
    primes_mono.lt_iff_lt.mp (h.trans_eq he.symm)
  exact (primes_mono.monotone hi).trans_eq he

theorem frequent_between {x : ℕ → ℕ} {q c : ℝ} (hx : StrictMono x)
    (hl : ∀ i, primes i ≤ x i) (hs : HasSum (term x) q) (hq : ¬dyadic (q-primeSeries))
    (hr : ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n) :
    ∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime := by
  have he : ¬ x =ᶠ[atTop] primes :=
    fun h ↦ hq (dyadic_of_eventuallyEq hs hasSum_primeSeries h)
  by_contra h
  obtain ⟨a,ha⟩ := eventually_atTop.mp (not_frequently.mp h)
  have hd : ∃ i ≥ a, primes i < x i := by
    by_contra! hf
    exact he (eventually_atTop.mpr ⟨a,fun i hi ↦ le_antisymm (hf i hi) (hl i)⟩)
  obtain ⟨i,hi,hd⟩ := hd
  have ht (j) (hj : i ≤ j) : primes j < x j := by
    induction j, hj using Nat.le_induction with
    | base => exact hd
    | succ j hj ih =>
      have hm : primes (j+1) ≤ x j := by
        by_contra! hu
        exact ha j (hi.trans hj) ⟨ih,hu,fun hp ↦ (next_prime_le ih hp).not_gt hu⟩
      exact hm.trans_lt (hx (Nat.lt_succ_self j))
  obtain ⟨n,hn,hg,hc,hp⟩ := (hr.and ((loglog_grows.eventually_gt_atTop c).and
    ((eventually_ge_atTop i).and (eventually_gt_atTop 0)))).exists
  have hn' : edits x primes n = n := by
    unfold edits
    rw [filter_eq_self.mpr (fun j hj ↦ (ht j (hc.trans (mem_Ico.mp hj).1)).ne'),
      Nat.card_Ico]
    omega
  rw [hn',mul_comm] at hn
  exact (mul_lt_mul_of_pos_right hg (show 0 < (n:ℝ) by positivity)).not_ge hn

theorem liftAlternative_proof : liftAlternative := by
  intro M N P d hd i
  have hb := (P.near i).2.1
  by_cases he : P.extra d i = 0
  · right
    rw [LiftPlan.output,he]
    omega
  obtain ⟨j,rfl⟩ := P.extra_nonzero he
  let a := P.edge j
  by_cases hg : P.cap a < step primes (P.aim a)
  · left
    have ha : P.endpoint j = P.aim a := ite_eq_left hg
    rw [← ha] at hg
    have hz : P.z (P.endpoint j+1) = primes (P.endpoint j+1) := by
      by_contra h
      exact hg.not_ge ((P.sparse _ h).trans (Nat.le_add_right ..))
    have h := (P.late_edge j).trans (P.stops a).1
    exact (P.fits hd _ h).2.trans_eq hz
  right
  have ha : P.endpoint j = a := ite_eq_right hg
  have hs := P.ends j
  have hl : P.digits j = 1 := by unfold LiftPlan.digits; unfold a at ha; omega
  rw [LiftPlan.output,LiftPlan.extra_at,LiftPlan.value]
  have hv : code (P.digits j) (fun i ↦ d (P.edge j+i)) ≤ 1 := by
    rw [hl]
    exact code_le (fun _ ↦ hd _) 1
  have := Nat.mul_le_mul_left M hv
  omega

end RokickiConstant.GapModel
