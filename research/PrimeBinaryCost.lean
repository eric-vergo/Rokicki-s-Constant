/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryVisits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The cost of a small dictionary with few exits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

variable {z : ℕ → Fin 2} {n k t : ℕ} {S : Finset (Block k)}

theorem visits_le {E T : ℝ} (hk : 0 < k) (hs : S.card ≤ 2*k) (he : 1 ≤ E) (ht : 1 ≤ T)
    (hu : ∀ i ≤ 3*n, |lead z i| ≤ E)
    (hb : ((omitted z n k S).card:ℝ) ≤ E*T)
    (hc : ((exits z n k S).card:ℝ) ≤ 4*k*T) :
    ((visits z n k S).card:ℝ) ≤ 32*k^2*(E*T) := by
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 1 ≤ (k:ℝ)*T := one_le_mul_of_one_le_of_one_le hK ht
  have h₂ : 1 ≤ E*T := one_le_mul_of_one_le_of_one_le he ht
  have h₃ : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have h₄ : (k:ℝ) ≤ k^2*(E*T) := h₃.trans (le_mul_of_one_le_right (sq_nonneg _) h₂)
  have h₅ : E*T ≤ (k:ℝ)^2*(E*T) :=
    le_mul_of_one_le_left (zero_le_one.trans h₂) (hK.trans h₃)
  have hx : ((omitted z n k S).card:ℝ) + k ≤ 2*k^2*(E*T) := by linarith
  have hy : ((exits z n k S).card:ℝ)+1 ≤ 5*k*T := by linarith
  have hz : 2*(⌊E⌋₊:ℝ)+1 ≤ 3*E := by linarith [Nat.floor_le (zero_le_one.trans he)]
  have hs' : (S.card:ℝ) ≤ 2*k := by exact_mod_cast hs
  refine (Nat.cast_le.mpr (visits_card (S := S) hk hu)).trans ?_
  push_cast
  have h₀ : 0 ≤ T := zero_le_one.trans ht
  have he₀ : 0 ≤ E := zero_le_one.trans he
  refine le_trans (add_le_add hx (mul_le_mul hy
    (mul_le_mul hs' hz (by positivity) (by positivity)) (by positivity) (by positivity))) ?_
  exact le_of_eq (by ring)

/-- A polylogarithmic factor is absorbed before choosing the word length. -/
theorem scale (A B K b c : ℝ) (hK : 0 < K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (log n)^A →
      32*K*(k:ℝ)^2*(log n)^B < b*exp (c*sqrt (log n)) := by
  have hl : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_exp_mul_div_rpow_atTop (2*(A*2+B)) c hc).comp
    (tendsto_sqrt_atTop.comp hl)
  filter_upwards [ht.eventually_gt_atTop (32*K/b),hl.eventually_gt_atTop 0]
    with n hn hp k hk
  change 0 < log n at hp
  change 32*K/b < exp (c*sqrt (log n)) / (sqrt (log n))^(2*(A*2+B)) at hn
  rw [Real.rpow_mul (by positivity : 0 ≤ sqrt (log n)) 2 (A*2+B),Real.rpow_two,
    Real.sq_sqrt hp.le,Real.rpow_add hp,Real.rpow_mul hp.le,Real.rpow_two] at hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
      (by positivity : 0 ≤ 32*K)) (by positivity : 0 ≤ (log n)^B)) ?_
  linarith only [(div_lt_div_iff₀ hb (by positivity)).mp hn]

/-- Few exits and few omitted starts contradict the local lower bound. -/
theorem many_exits {K T b L : ℝ} (hn : 0 < n) (ht : t^2+1 < 2*k) (hs : S.card ≤ k+t)
    (hT : 1 ≤ T) (he : 1 ≤ K*n/T^2) (hL : 0 ≤ L)
    (hu : ∀ i ≤ 3*n, |lead z i| ≤ K*n/T^2)
    (hw : ∀ f, budget z n k f → b*n ≤ L * ∑ i ∈ Ico n (2*n), f i)
    (hc : 32*K*(k:ℝ)^2*L < b*T)
    (hb : ((omitted z n k S).card:ℝ) ≤ K*n/T) :
    4*k*T < ((exits z n k S).card:ℝ) := by
  by_contra! hd
  have htk : t ≤ k := by by_contra! h; nlinarith
  have hp := zero_lt_one.trans_le hT
  have het : K*n/T^2*T = K*n/T := by field_simp
  have hm := visits_le (by omega : 0 < k) (S := S) (by omega) he hT hu (by rw [het]; exact hb) hd
  obtain ⟨f,hf,hf'⟩ := visit_budget ht hs htk
  have hle := (hw f hf).trans (mul_le_mul_of_nonneg_left (hf'.trans hm) hL)
  rw [het] at hle
  have hx : b*(n:ℝ) ≤ 32*K*k^2*L*n/T := hle.trans (le_of_eq (by ring))
  linarith only [(le_div_iff₀ hp).mp hx,mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn)]

end RokickiConstant.MarkedMoments.Lag.Binary
