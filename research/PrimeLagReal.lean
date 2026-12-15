/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagRealTargets

/-! # Real powers, prefix lower density, and a small check using the actual digits -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments.Lag

theorem real_powers (h : primeLagLaw) : primeLagRealLaw := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,hc,fun A _ ↦ ?_⟩
  filter_upwards [hs ⌈A⌉₊,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn hl d hd h'
  exact hn d hd (h'.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A)))

theorem prefix_lower (h : primeLagLaw) : fixedLagLaw := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c/3,by positivity,fun d hd ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (hs 1),
    ht.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)),
    eventually_ge_atTop 2] with N hn hl hN a ha
  have hcard : lagCount (N/2) d a ≤
      #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_range.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have hn' : (N:ℝ) ≤ 3 * ((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  refine le_trans ?_ ((hn d hd (by simpa using hl) a ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left hn' hc.le]

private theorem digit_at {i p : ℕ} (hp : p.Prime) (hi : Nat.count Nat.Prime p = i+1) :
    rokickiDigit i = if p % 4 = 3 then 1 else 0 := by
  rw [rokickiDigit,← hi,Nat.nth_count hp]

theorem sample_proof : lagSample := by
  have h4 : rokickiDigit 4 = 0 := digit_at (p:=13) (by decide) (by decide)
  have h5 : rokickiDigit 5 = 0 := digit_at (p:=17) (by decide) (by decide)
  have h6 : rokickiDigit 6 = 1 := digit_at (p:=19) (by decide) (by decide)
  have h7 : rokickiDigit 7 = 1 := digit_at (p:=23) (by decide) (by decide)
  have he : Ico 4 (2*4-1) = ({4,5,6} : Finset ℕ) := by decide
  have he' : Ico 4 (2*4-2) = ({4,5} : Finset ℕ) := by decide
  unfold lagSample lagCount lagMatches
  rw [he,he']
  norm_num [filter_insert,filter_singleton,h4,h5,h6,h7]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.sample_proof
