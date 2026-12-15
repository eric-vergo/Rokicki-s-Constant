/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordBalance

/-! # Exposing both ends of a prime digit run -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

noncomputable def triple (i : ℕ) : ℕ × ℕ × ℕ :=
  (rokickiDigit i,rokickiDigit (i+1),rokickiDigit (i+2))

private theorem no_constant {n q i a : ℕ} {E : ℝ} (ha : a ≤ 1)
    (hq : 2*E < q) (he : ∀ x ≤ 3*n, |Switch.lead x| ≤ E) (hi : i+q ≤ 3*n)
    (h : ∀ x, i ≤ x → x < i+q → rokickiDigit x = a) : False := by
  have hc : Switch.lead (i+q) - Switch.lead i = q * (1-2*(a:ℝ)) := by
    unfold Switch.lead
    rw [← sum_Ico_eq_sub _ (Nat.le_add_right i q)]
    have hf (x : ℕ) (hx : x ∈ Ico i (i+q)) : raceSign x = 1-2*(a:ℝ) := by
      rw [← h x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2]
      unfold raceSign rokickiDigit oddPrime
      split <;> norm_num
    rw [sum_congr rfl hf,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
  have hb := abs_sub (Switch.lead (i+q)) (Switch.lead i)
  have hz : |1-2*(a:ℝ)| = 1 := by interval_cases a <;> norm_num
  rw [hc,abs_mul,Nat.abs_cast,hz,mul_one] at hb
  linarith [he _ hi,he i (by omega)]

theorem ends {n q i a : ℕ} {G : Finset ℕ} {E : ℝ} (ha : a ≤ 1)
    (hq : 2*E < q) (he : ∀ x ≤ 3*n, |Switch.lead x| ≤ E) (hi : q ≤ i)
    (hi' : i+q ≤ 3*n) (hg : ∀ x, i-q ≤ x → x ≤ i+q → x ∈ G)
    (hx : rokickiDigit i = a) (hy : rokickiDigit (i+1) = a) :
    (a,a,1-a) ∈ G.image triple ∧ (1-a,a,a) ∈ G.image triple := by
  constructor
  · by_contra hn
    apply no_constant ha hq he hi'
    intro x hix hx'
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h : x ≤ i+1
      · rcases (show x = i ∨ x = i+1 by omega) with rfl|rfl <;> assumption
      by_contra hd
      have hd' : rokickiDigit x = 1-a := by have := rokickiDigit_le_one x; omega
      refine hn (mem_image.mpr ⟨x-2,hg _ (by omega) (by omega),?_⟩)
      rw [triple,ih (x-2) (by omega) (by omega) (by omega),
        ih (x-2+1) (by omega) (by omega) (by omega),Nat.sub_add_cancel (by omega),hd']
  · by_contra hn
    apply no_constant (i := i-q) ha hq he (by omega)
    have left (t : ℕ) (ht : t ≤ q) : rokickiDigit (i-t) = a := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        by_cases h : t = 0
        · simpa [h] using hx
        by_contra hd
        have hd' : rokickiDigit (i-t) = 1-a := by have := rokickiDigit_le_one (i-t); omega
        have h₁ : rokickiDigit (i-t+1) = a := by
          rw [show i-t+1 = i-(t-1) by omega]
          exact ih _ (by omega) (by omega)
        have h₂ : rokickiDigit (i-t+2) = a := by
          by_cases h' : t = 1
          · rwa [show i-t+2 = i+1 by omega]
          rw [show i-t+2 = i-(t-2) by omega]
          exact ih _ (by omega) (by omega)
        exact hn (mem_image.mpr ⟨i-t,hg _ (by omega) (by omega),by rw [triple,hd',h₁,h₂]⟩)
    intro x hl hr
    simpa only [show i-(i-x) = x by omega] using left (i-x) (by omega)

theorem six_card {G : Finset ℕ}
    (he : ∀ a : ℕ, a ≤ 1 → (a,a,1-a) ∈ G.image triple ∧ (1-a,a,a) ∈ G.image triple)
    (hp : ∀ a : ℕ, a ≤ 1 → ∃ b : ℕ, b ≤ 1 ∧ (a,b,a) ∈ G.image triple) :
    6 ≤ (G.image (primeBlock 3)).card := by
  obtain ⟨u,hu,hu'⟩ := hp 0 (by decide)
  obtain ⟨v,hv,hv'⟩ := hp 1 (by decide)
  let R : Finset (ℕ × ℕ × ℕ) := {(0,0,1),(1,0,0),(1,1,0),(0,1,1),(0,u,0),(1,v,1)}
  have hc : R.card = 6 := by unfold R; interval_cases u <;> interval_cases v <;> decide
  have hr : R ⊆ G.image triple := by
    simp only [R,insert_subset_iff,singleton_subset_iff]
    exact ⟨(he 0 (by decide)).1,(he 0 (by decide)).2,(he 1 le_rfl).1,(he 1 le_rfl).2,hu',hv'⟩
  let f (w : Fin 3 → Fin 2) : ℕ × ℕ × ℕ := (w 0,w 1,w 2)
  have hf : (G.image (primeBlock 3)).image f = G.image triple := by rw [image_image]; rfl
  rw [← hc]
  exact (card_le_card hr).trans (hf ▸ card_image_le (s := G.image (primeBlock 3)) (f := f))

end RokickiConstant.MarkedMoments.Lag.Words
