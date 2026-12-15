/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordReturn

/-! # The square-root gain from a bound on returns -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem loop_obstruction (hl : loopLaw) {n k t : ℕ} {S : Finset (Fin k → Fin 2)}
    (ht : 2*t^2+t < k) (hs : S.card ≤ k+t) : ¬ oppositeIn n k S := by
  rintro ⟨x,y,u,v,_,_,_,_,hxy,huv,e,f,g,h,h',hr,hd⟩
  exact ht.not_ge (hl k t (by omega) S hs x y u v hxy huv e f g h h' hr hd)

theorem escape_of_returns (hl : loopLaw) (hr : returnLaw) : loopEscapeLaw := by
  obtain ⟨c,hc,h⟩ := hr
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [h A hA] with n hn k t ht hk S hs
  exact le_of_not_gt fun hlt ↦ loop_obstruction hl ht hs
    ((hn k (by omega) hk).1 S (by omega) hlt)

theorem limit_of_returns (hl : loopLaw) (hr : returnLaw) : loopLimitLaw := by
  obtain ⟨c,hc,h⟩ := hr
  refine ⟨c,hc,?_⟩
  filter_upwards [h 2 (by norm_num),lengths hc] with n hn hd k t ht hk
  have hm := (hn k (by omega) (hd k hk)).2
  have h₂ : (2:ℝ)^k ≤ n / (exp (c * sqrt (log n)))^2 := by
    rw [div_eq_mul_inv,← exp_nat_mul,← Real.exp_neg]
    rw [show -(((2:ℕ):ℝ) * (c * sqrt (log n))) = -(2*c)*sqrt (log n) by push_cast; ring]
    exact hk
  by_contra! hlt
  exact loop_obstruction hl ht (Nat.le_of_lt_succ hlt) (hm h₂ (by omega))

theorem root_gain {k m : ℕ} (hk : 0 < k)
    (h : ∀ t : ℕ, 2*t^2+t < k → k+t+1 ≤ m) :
    k + sqrt (k/3:ℝ) ≤ (m:ℝ) := by
  have hm := h 0 (by simpa using hk)
  have hx : k ≤ 2*(m-k)^2+(m-k) := by
    by_contra! hl
    have := h (m-k) hl
    omega
  have ht : m-k ≤ (m-k)^2 := by
    have hh : 1 ≤ m-k := by omega
    simpa using (pow_le_pow_right₀ hh (by norm_num : 1 ≤ 2))
  have hz : (k:ℝ) ≤ 3*((m-k:ℕ):ℝ)^2 := by
    exact_mod_cast (show k ≤ 3*(m-k)^2 by omega)
  have hs : sqrt (k/3:ℝ) ≤ ((m-k:ℕ):ℝ) :=
    (sqrt_le_iff.mpr ⟨by positivity,by linarith⟩)
  rw [Nat.cast_sub (by omega : k ≤ m)] at hs
  linarith

theorem root_of_limit (hl : loopLimitLaw) : rootAbundanceLaw := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,fun γ _ hγ ↦ ?_⟩
  filter_upwards [h,gamma_range c γ hγ] with n hn hh k hk hL
  exact root_gain hk (fun t ht ↦ hn k t ht (hL.trans hh))

end RokickiConstant.MarkedMoments.Lag.Words
