/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordPeriod
import research.PrimeSwitchAverage

/-! # Long low-complexity intervals have balanced periodic tails -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private theorem integral_lead (i : ℕ) : ∃ z : ℤ, Switch.lead i = z := by
  induction i with
  | zero => exact ⟨0,by simp [Switch.lead]⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    rw [lead_step,hz,raceSign]
    split
    · exact ⟨z+(-1),by push_cast; rfl⟩
    · exact ⟨z+1,by push_cast; rfl⟩

private theorem zero_step {a b p q : ℕ} {E : ℝ}
    (hq : 2*E < q) (hl : a+q*p ≤ b)
    (hb : ∀ i ≤ b, |Switch.lead i| ≤ E)
    (h : ∀ i, a ≤ i → i+p < b → raceSign (i+p) = raceSign i) :
    ∀ i, a ≤ i → i+p ≤ b → Switch.lead (i+p) = Switch.lead i := by
  let d := Switch.lead (a+p) - Switch.lead a
  have hc (i : ℕ) (hi : a ≤ i) (hb' : i+p ≤ b) : Switch.lead (i+p) - Switch.lead i = d := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [Nat.succ_add,lead_step,lead_step,h i hi (by omega),add_sub_add_right_eq_sub]
      exact ih (by omega)
  have ht (r : ℕ) (hr : a+r*p ≤ b) : Switch.lead (a+r*p) - Switch.lead a = r*d := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,← add_assoc] at hr ⊢
      rw [Nat.cast_succ,add_mul,one_mul,← ih (by omega),← hc (a+r*p) (by omega) hr]
      ring
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨u,hu⟩ := integral_lead (a+p)
    obtain ⟨v,hv⟩ := integral_lead a
    have he : d = ((u-v:ℤ):ℝ) := by rw [Int.cast_sub,← hu,← hv]
    have hz : u-v ≠ 0 := fun e ↦ hn (by rw [he,e,Int.cast_zero])
    have h₁ : 1 ≤ |d| := by
      rw [he]
      exact_mod_cast (show (1:ℤ) ≤ |u-v| by have := abs_pos.mpr hz; omega)
    have hu' := abs_sub (Switch.lead (a+q*p)) (Switch.lead a)
    rw [ht q hl,abs_mul,Nat.abs_cast] at hu'
    nlinarith [hb _ hl,hb a (by omega),Nat.cast_nonneg (α := ℝ) q]
  exact fun i hi hi' ↦ sub_eq_zero.mp ((hc i hi hi').trans hd)

theorem short_span {a b : ℕ} (h : a ≤ b) : |Switch.lead b - Switch.lead a| ≤ ((b-a:ℕ):ℝ) := by
  unfold Switch.lead
  rw [← sum_Ico_eq_sub _ h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (x : ℕ) : |raceSign x| ≤ 1 := by unfold raceSign; split <;> norm_num
  simpa using sum_le_card_nsmul (Ico a b) (fun x ↦ |raceSign x|) 1 (fun x _ ↦ hs x)

theorem balanced {a b k q : ℕ} {E : ℝ} (hk : 0 < k) (hq : 2*E < q)
    (hl : a+(q+1)*k ≤ b) (hb : ∀ i ≤ b, |Switch.lead i| ≤ E)
    (h : ((Ico a b).image (primeBlock k)).card ≤ k) :
    ∀ i, a ≤ i → i ≤ b → |Switch.lead i - Switch.lead a| ≤ 2*(k:ℝ) := by
  have he : 0 ≤ E := (abs_nonneg _).trans (hb b le_rfl)
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  rw [Nat.succ_mul] at hl
  have hpos := Nat.mul_pos hq' hk
  obtain ⟨p,hp,hpk,hs⟩ := periodic_suffix (by omega : a+k < b) h
  have hm := Nat.mul_le_mul_left q hpk
  have ht := zero_step hq (by omega : a+k+q*p ≤ b) hb hs
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hi'
    by_cases hx : a+k+p ≤ i
    · rw [← Nat.sub_add_cancel (by omega : p ≤ i),
        ht (i-p) (by omega) (by omega)]
      exact ih (i-p) (by omega) (by omega) (by omega)
    · exact (short_span hi).trans (by exact_mod_cast (show i-a ≤ 2*k by omega))

end RokickiConstant.MarkedMoments.Lag.Words
