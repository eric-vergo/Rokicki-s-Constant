/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftPlan
import research.GapInterval

/-! # Exact interval of weighted sums for the compressed lifts -/

open Filter Finset Real
namespace RokickiConstant.GapModel.LiftPlan

variable {M N : ℕ} (P : LiftPlan M N)

noncomputable def output (d : ℕ → ℕ) (i : ℕ) := P.z i + P.extra d i

theorem fits {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (i : ℕ) (hi : P.A ≤ i) :
    P.output d i ≤ primes i + P.cap i ∧ P.output d i < P.z (i+1) := by
  have h := P.room i hi
  have hb := (P.near i).2.1
  by_cases he : P.extra d i = 0
  · rw [output,he]
    have := P.pos
    unfold cap
    omega
  obtain ⟨j,rfl⟩ := P.extra_nonzero he
  rw [output,extra_at,value]
  let a := P.edge j
  have hw := (P.stops a).2
  have hl := P.width a
  have hs := P.ends j
  have hl' : P.digits j ≤ P.L a := by
    unfold digits
    change P.endpoint j ≤ a + P.L a - 1 at hw
    change P.edge (j+1) - a ≤ _
    omega
  have hv := code_le (d := fun i ↦ d (P.edge j+i)) (fun i ↦ hd _) (P.digits j)
  have hc := Nat.mul_le_mul_left M ((hv.trans (Nat.sub_le _ _)).trans
    (Nat.pow_le_pow_right (by decide) hl'))
  have h₁ : P.z (P.endpoint j) + M * code (P.digits j) (fun i ↦ d (P.edge j+i)) ≤
      primes (P.endpoint j) + P.cap a := by unfold cap; omega
  refine ⟨h₁.trans (Nat.add_le_add_left (P.cap_mono (P.stops a).1) _),?_⟩
  by_cases hg : P.cap a < step primes (P.aim a)
  · have ha : P.endpoint j = P.aim a := ite_eq_left hg
    rw [← ha,step] at hg
    exact h₁.trans_lt (lt_of_lt_of_le (by omega) (P.near _).1)
  have ha : P.endpoint j = a := ite_eq_right hg
  have hlen : P.digits j = 1 := by unfold digits; unfold a at ha; omega
  rw [hlen] at hv
  have hh := Nat.mul_le_mul_left M (show code (P.digits j) (fun i ↦ d (P.edge j+i)) ≤ 1 by
    rw [hlen]; exact hv)
  have := P.pos
  omega

noncomputable def amp (i : ℕ) := if P.A ≤ i then M else 0

theorem edge_sum (d : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ range (P.edge j), term (P.output d) i =
      ∑ i ∈ range (P.edge j), term (fun i ↦ P.z i + P.amp i*d i) i := by
  induction j with
  | zero =>
    refine sum_congr rfl fun i hi ↦ ?_
    have hl : i < P.A := mem_range.mp hi
    simp [term,output,P.early_extra hl,amp,not_le.mpr hl]
  | succ j ih =>
    have hp := (P.rising (show j < j+1 by omega)).le
    rw [← sum_range_add_sum_Ico _ hp,
      ← sum_range_add_sum_Ico (term (fun i ↦ P.z i + P.amp i*d i)) hp,ih]
    congr 1
    unfold output
    rw [term_sum_add,term_sum_add,P.local_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
    simp only [term,amp,ite_eq_left ((P.late_edge j).trans (mem_Ico.mp hi).1)]

theorem cap_le {i : ℕ} (hi : P.A ≤ i) : P.cap i ≤ primes i := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine (P.size _ hi).trans ?_
  have hp := P.pos.trans_le (P.start.trans hi)
  exact (log_le_self (by positivity)).trans (Nat.cast_le.mpr (primes_mono.id_le _))

theorem interval : ∃ a b : ℝ, a < b ∧ ∀ y ∈ Set.Icc a b, ∃ x : ℕ → ℕ,
    (∃ d : ℕ → ℕ, (∀ i, d i ≤ 1) ∧ x = P.output d) ∧ HasSum (term x) y := by
  apply intervalLaw_proof _ P.z P.amp
  · intro i
    rcases le_total i P.A with h|h
    · rw [P.early _ h]; omega
    have := P.cap_le h
    have := (P.near i).2.1
    unfold cap at *
    omega
  · intro i
    have hp : i ≤ primes i := primes_mono.id_le i
    have := P.start
    unfold amp
    split <;> omega
  · intro i j hij
    unfold amp
    split <;> split <;> omega
  · exact ⟨P.A,by simp [amp,P.pos]⟩
  · intro d hd
    refine ⟨P.output d, ⟨d,hd,rfl⟩, ?_, frequently_atTop.mpr fun n ↦
      ⟨P.edge n,P.rising.id_le _,P.edge_sum d n⟩⟩
    intro i
    rcases lt_or_ge i P.A with h|h
    · rw [output, P.early_extra h, P.early i h.le]; omega
    have := P.cap_le h
    have := (P.fits hd i h).1
    omega

theorem properties {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) :
    StrictMono (P.output d) ∧ (∀ i < N, P.output d i = primes i) ∧
    (∀ i, primes i ≤ P.output d i ∧ P.output d i ≡ primes i [MOD M]) ∧
    (∀ᶠ i in atTop, (P.output d i : ℝ) ≤ primes i + log i) := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_, ?_, ?_⟩
  · intro i
    apply lt_of_lt_of_le _ (Nat.le_add_right (P.z (i+1)) (P.extra d (i+1)))
    rcases lt_or_ge i P.A with h|h
    · rw [output,P.early_extra h,P.early i h.le,add_zero]
      exact (primes_mono (Nat.lt_succ_self i)).trans_le (P.near _).1
    exact (P.fits hd i h).2
  · intro i hi
    have h := hi.trans_le P.late
    rw [output,P.early_extra h,P.early i h.le,add_zero]
  · intro i
    refine ⟨(P.near i).1.trans (Nat.le_add_right ..), Nat.ModEq.trans ?_ (P.near i).2.2⟩
    by_cases h : P.extra d i = 0
    · rw [output,h,add_zero]
    obtain ⟨j,rfl⟩ := P.extra_nonzero h
    simp [output,extra_at,value,Nat.ModEq,Nat.add_mod]
  · filter_upwards [eventually_ge_atTop P.A] with i hi
    have h := (Nat.cast_le (α := ℝ)).mpr (P.fits hd i hi).1
    rw [Nat.cast_add] at h
    exact h.trans (add_le_add (le_refl _) (P.size _ hi))

end RokickiConstant.GapModel.LiftPlan
