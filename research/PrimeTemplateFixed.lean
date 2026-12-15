/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateChangeTargets
import research.RootGridPrefix

/-! # Positive lower density for changes after a fixed non-dyadic shift -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

theorem positiveChanges_of_period (h : changeLaw) {u : ℤ} {t q P : ℕ} (hq : 0 < q)
    (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q]) (hu : ¬ q ∣ u.natAbs) :
    positiveChanges (rokickiConstant - u / ((2:ℝ)^t*q)) := by
  obtain ⟨c,hc,hs⟩ := h 1 zero_lt_one
  let K := (P:ℝ)^((2:ℝ)+1)
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun N : ℕ ↦ N/4) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (4*n)] with N hN
    omega
  have hl : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/(8*K),by positivity,?_⟩
  filter_upwards [ht.eventually (hs 1 zero_lt_one.le),ht.eventually (hl.eventually_ge_atTop P),
    ht.eventually_ge_atTop t,eventually_ge_atTop (4*P+4)] with N hn h₁ h₂ hN
  let x := rokickiConstant - u / ((2:ℝ)^t*q)
  have hv : c * ((N/4 : ℕ):ℝ) ≤ K * changes x (N/4) (2*(N/4)+P) :=
    hn P hp (by simpa using h₁) u t q h₂ hq hm hu
  have hm' : changes x (N/4) (2*(N/4)+P) ≤ changes x 0 (N-1) := by
    exact card_le_card (filter_subset_filter _ (Ico_subset_Ico (by omega) (by omega)))
  have hn' : (N:ℝ) ≤ 8 * ((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 8*(N/4) by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn' hc.le,hv,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm') hK.le]

theorem fixedChangeLaw_of_change (h : changeLaw) : fixedChangeLaw := by
  constructor
  · intro u t q hq h₂ hu
    obtain ⟨hp,hm⟩ := rootGrid_order_period hq h₂
    exact positiveChanges_of_period h hq hp hm hu
  · simpa using positiveChanges_of_period (u := 1) (t := 0) (P := 2) (q := 3)
      h (by decide) (by decide) (by decide) (by decide)

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.fixedChangeLaw_of_change
