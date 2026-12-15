/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalSplice

/-! # A common prefix realizing the maximum length for each excess -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal

def run (m i : ℕ) : Fin 2 := if i % (2*m+1) < m then 1 else 0

lemma run_period (m : ℕ) : Function.Periodic (run m) (2*m+1) :=
  fun i ↦ by simp [run]

lemma run_score (m : ℕ) : score (run m) (2*m+1) = 1 := by
  have h₁ : score (run m) m = -(m:ℤ) := by
    have h : score (run m) m = ∑ _i ∈ range m, (-1:ℤ) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp [weight,valDigit,run,Nat.mod_eq_of_lt (by omega : i < 2*m+1),hi']
    simpa using h
  have h₂ : (∑ i ∈ range (m+1), weight (run m) (m+i)) = ∑ _i ∈ range (m+1), (1:ℤ) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp [weight,valDigit,run,Nat.mod_eq_of_lt (by omega : m+i < 2*m+1)]
  unfold score at h₁ ⊢
  rw [show 2*m+1 = m+(m+1) by omega,sum_range_add,h₁,h₂]
  simp

lemma many_periods {f : Stream} {p : ℕ} (hf : Function.Periodic f p)
    (a i : ℕ) : f (a*p+i) = f i := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,show a*p+p+i = a*p+i+p by omega,hf,ih]

lemma many_score {f : Stream} {p : ℕ} (hf : Function.Periodic f p)
    (hs : score f p = 1) (a : ℕ) : score f (a*p) = a := by
  induction a with
  | zero => simp [score]
  | succ a ih =>
    have h : (∑ i ∈ range p, weight f (a*p+i)) = score f p := by
      apply sum_congr rfl
      intro i _
      simp only [weight,valDigit,many_periods hf a i]
      rfl
    unfold score at ih ⊢
    rw [Nat.succ_mul,sum_range_add,ih,h,hs,Nat.cast_succ]

/-- Write t=m+a+1, with a=m or a=m−1. The second block consists
of a complete periods and a+1 ones. Its first aP+m letters agree
with the periodic stream, including when m=a=0. -/
theorem peak (t : ℕ) (ht : 0 < t) :
    ∃ (z : Stream) (p v K : ℕ), 2*K ≤ t^2+1 ∧ t^2+1 < 2*(K+1) ∧
      score z p = 1 ∧ (∑ i ∈ range (v-p), weight z (p+i)) = -1 ∧
      opposite z K 0 p p v ∧ visits z K 0 p p v ≤ K+t := by
  let m := t/2
  let a := (t-1)/2
  have he : t = m+a+1 := by unfold m a; omega
  have hma : a ≤ m ∧ m ≤ a+1 := by unfold m a; omega
  let p := 2*m+1
  let K := a*p+m+1
  let q := a*p+(a+1)
  let f := run m
  let g := prepend (a*p) f (fun _ ↦ 1)
  have hp : 0 < p := by unfold p; omega
  have hq : K-1 ≤ q := by unfold K q; omega
  have hK : 2*K ≤ t^2+1 ∧ t^2+1 < 2*(K+1) := by
    unfold K p
    rw [he]
    rcases (show m = a ∨ m = a+1 by omega) with h|h <;> rw [h] <;> constructor <;> nlinarith
  have hf : Function.Periodic f p := run_period m
  have hs : score f p = 1 := run_score m
  have hg : score g q = -1 := by
    unfold g q
    rw [score_cut,many_score hf hs]
    simp [score,weight,valDigit]
  have hx (i : ℕ) (hi : i < K-1) : f i = g i := by
    rcases lt_or_ge i (a*p) with h|h
    · exact (prepend_head h).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have hj : j < m := by unfold K at hi; omega
    unfold g
    rw [prepend_tail,many_periods hf a j]
    simp [f,run,Nat.mod_eq_of_lt (by omega : j < 2*m+1),hj]
  obtain ⟨h₁,h₂⟩ := splice_scores hs hg
  obtain ⟨ha,hb,hc⟩ := splice_words hp hq hf hx
  refine ⟨splice p q f g,p,2*p+2*q,K,hK.1,hK.2,h₁,h₂,
    ⟨hp,by omega,ha,ha,hb,?_,by rw [h₂]; decide⟩,?_⟩
  · simp only [Nat.sub_zero,zero_add]
    change 0 < score _ p
    rw [h₁]; decide
  · exact hc.trans (by unfold K q p; omega)

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal
