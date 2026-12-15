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

theorem sharp_loop_obstruction (hl : sharpLoopLaw) {n k t : ℕ} {S : Finset (Fin k → Fin 2)}
    (ht : t^2+1 < 2*k) (hs : S.card ≤ k+t) : ¬ oppositeIn n k S := by
  rintro ⟨x,y,u,v,_,_,_,_,hxy,huv,e,f,g,h,h',hr,hd⟩
  exact ht.not_ge (hl k t (by omega) S hs x y u v hxy huv e f g h h' hr hd)

private def excluded (k t : ℕ) : Prop :=
  0 < k ∧ t ≤ k ∧ ∀ n (S : Finset (Fin k → Fin 2)), S.card ≤ k+t → ¬ oppositeIn n k S

private theorem sharp_excluded (hl : sharpLoopLaw) {k t : ℕ} (ht : t^2+1 < 2*k) :
    excluded k t := by
  refine ⟨by omega, ?_, fun _ _ hs ↦ sharp_loop_obstruction hl ht hs⟩
  by_contra! h
  nlinarith

private theorem escape (hr : returnLaw) (R : ℕ → ℕ → Prop)
    (hR : ∀ k t, R k t → excluded k t) :
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, R k t → (k:ℝ) ≤ (log n)^A →
      ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+t →
        exp (c * sqrt (log n)) ≤ (misses n k S : ℝ) := by
  obtain ⟨c,hc,h⟩ := hr
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [h A hA] with n hn k t ht hk S hs
  obtain ⟨h₁,h₂,h₃⟩ := hR k t ht
  exact le_of_not_gt fun hlt ↦ h₃ n S hs ((hn k h₁ hk).1 S (by omega) hlt)

private theorem limit (hr : returnLaw) (R : ℕ → ℕ → Prop)
    (hR : ∀ k t, R k t → excluded k t) :
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k t : ℕ, R k t → (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) →
      k+t+1 ≤ #{w : Fin k → Fin 2 | exp (c * sqrt (log n)) ≤ (copies n k w : ℝ)} := by
  obtain ⟨c,hc,h⟩ := hr
  refine ⟨c,hc,?_⟩
  filter_upwards [h 2 (by norm_num),lengths hc] with n hn hd k t ht hk
  obtain ⟨h₁,h₂,h₃⟩ := hR k t ht
  have hm := (hn k h₁ (hd k hk)).2
  have he : (2:ℝ)^k ≤ n / (exp (c * sqrt (log n)))^2 := by
    rw [div_eq_mul_inv,← exp_nat_mul,← Real.exp_neg]
    rw [show -(((2:ℕ):ℝ) * (c * sqrt (log n))) = -(2*c)*sqrt (log n) by push_cast; ring]
    exact hk
  by_contra! hlt
  exact h₃ n _ (Nat.le_of_lt_succ hlt) (hm he (by omega))

theorem escape_of_returns (hl : loopLaw) (hr : returnLaw) : loopEscapeLaw :=
  escape hr (fun k t ↦ 2*t^2+t < k) fun _ _ ht ↦
    ⟨by omega, by omega, fun _ _ hs ↦ loop_obstruction hl ht hs⟩

theorem limit_of_returns (hl : loopLaw) (hr : returnLaw) : loopLimitLaw :=
  limit hr (fun k t ↦ 2*t^2+t < k) fun _ _ ht ↦
    ⟨by omega, by omega, fun _ _ hs ↦ loop_obstruction hl ht hs⟩

theorem sharp_escape_of_returns (hl : sharpLoopLaw) (hr : returnLaw) : sharpLoopEscapeLaw :=
  escape hr (fun k t ↦ t^2+1 < 2*k) fun _ _ ↦ sharp_excluded hl

theorem sharp_limit_of_returns (hl : sharpLoopLaw) (hr : returnLaw) : sharpLoopLimitLaw :=
  limit hr (fun k t ↦ t^2+1 < 2*k) fun _ _ ↦ sharp_excluded hl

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

theorem sharp_root_gain {k m : ℕ} (hk : 0 < k)
    (h : ∀ t : ℕ, t^2+1 < 2*k → k+t+1 ≤ m) : k + gain k ≤ m := by
  have hm := h 0 (by norm_num; omega)
  have hx : 2*k ≤ (m-k)^2+1 := by
    by_contra! hl
    have := h (m-k) hl
    omega
  have hz : 2*(k:ℝ) ≤ ((m-k:ℕ):ℝ)^2+1 := by exact_mod_cast hx
  have hs : gain k ≤ m-k :=
    Nat.ceil_le.mpr (sqrt_le_iff.mpr ⟨by positivity, by linarith⟩)
  omega

theorem sharp_root_of_limit (hl : sharpLoopLimitLaw) : sharpRootLimitLaw := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn k hk hL
  exact sharp_root_gain hk (fun t ht ↦ hn k t ht hL)

theorem sharp_abundance_of_limit (hl : sharpRootLimitLaw) : sharpRootAbundanceLaw := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,fun γ _ hγ ↦ ?_⟩
  filter_upwards [h,gamma_range c γ hγ] with n hn hh k hk hL
  exact hn k hk (hL.trans hh)

end RokickiConstant.MarkedMoments.Lag.Words
