/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateWindow
import research.PrimeTemplateMean

/-! # Lower bound for the mass of a discrepancy budget -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Band

private theorem moment_loss {r d : ℕ} {K κ C ε : ℝ}
    (hr : 2 ≤ r) (hd : 0 < d) (hk : 0 < κ)
    (hk₁ : 1 ≤ K) (hk₂ : 24*C ≤ K*κ) (hε : 2*(r:ℝ) ≤ (1+ε)*(2*r-1)) :
    24*C*(d:ℝ)^(2*r) ≤ κ*(K*(d:ℝ)^(1+ε))^(2*r-1) := by
  have hK : 24*C ≤ κ*K^(2*r-1) := hk₂.trans (by
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hk₁ (by omega)) hk.le)
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [mul_pow,← mul_assoc]
  refine mul_le_mul hK ?_ (by positivity) (by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hD
  rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
  push_cast
  exact hε

theorem lower {n H P r : ℕ} {m κ C K ε : ℝ} {f : ℕ → ℝ}
    (h : budget n P m f) (T : ℕ → ℝ) (hr : 2 ≤ r) (hp : 0 < P)
    (hk : 0 < κ) (hk₁ : 1 ≤ K) (hk₂ : 24*C ≤ K*κ)
    (hε : 2*(r:ℝ) ≤ (1+ε)*(2*r-1)) (hh : 0 < H)
    (hb : ((oddPrime (2*n):ℝ) + H) * ((4*P:ℕ):ℝ)^2 ≤ κ * H * n / 2)
    (ht : κ * H * n ≤ projection n H T)
    (hw : weightedEven r n H T ≤ C * ((4*P:ℕ):ℝ)^(2*r) * H * (n:ℝ)) :
    κ / (8*K*4^(1+ε)) * n ≤ (P:ℝ)^(1+ε) * ∑ i ∈ Ico n (2*n), (f i + |m|) := by
  let d := 4*P
  let L := K * (d:ℝ)^(1+ε)
  have hK : 0 < K := by linarith
  have hd : 0 < d := by unfold d; omega
  have hl : 0 < L := by unfold L; positivity
  have hu : 3 * weightedEven r n H T / L^(2*r-1) ≤ κ*H*n/8 := by
    rw [div_le_iff₀ (by positivity)]
    have hx : 24*C*(d:ℝ)^(2*r) ≤ κ*L^(2*r-1) := moment_loss hr hd hk hk₁ hk₂ hε
    change weightedEven r n H T ≤ C*(d:ℝ)^(2*r)*H*(n:ℝ) at hw
    linarith only [hw,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (H:ℝ)*n)]
  have hv := clip_sum h (by omega : 1 ≤ r) hl H T
  have he : κ * H * n ≤ 8 * L * (H * ∑ i ∈ Ico n (2*n), (f i + |m|)) := by
    linarith only [hu,hv,weighted_projection h H T,hb,ht]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < H)
  dsimp only [L,d] at he
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity)] at he
  linarith only [he]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.lower
