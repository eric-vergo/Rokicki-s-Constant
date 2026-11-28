/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasComparison
import research.CrossBaseMeasurementEndpoints

/-! # Measurement gaps and the optimal prime-prediction error -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- At every radix at least three, the infimum over all wrong prefixes with one fixed
seed is asymptotic to an explicit multiple of the optimal binary prediction error. -/
theorem measurementGapLaw_proof : measurementGapLaw := by
  intro b hb
  let c := 2*((b:ℝ)-1)/(b-2)
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 2 ≤ c := (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨S,hS⟩ := eventually_atTop.mp (eventually_bias_gap_comparable hb)
  refine ⟨S,?_⟩
  have bounds (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) : ∀ᶠ N : ℕ in atTop,
      (competingBiasErrors b S N).Nonempty ∧
      (c-q)*PNT.optimalError N ≤ measurementGap b S N ∧
      measurementGap b S N ≤ (c+q)*PNT.optimalError N := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_bias_gap_relative hb hq)
    have small : Tendsto (fun N ↦ (c-q)*PNT.optimalError N) atTop (𝓝 0) := by
      simpa using (optimalError_tendsto_zero.const_mul (c-q))
    filter_upwards [eventually_nearest_competitor (max S T),
      small.eventually_lt_const (optimalError_pos T)] with N hw hsmall
    obtain ⟨m,hm,hmN,d,hd,hp,hn,hx⟩ := hw
    have hmem : |streamBias b d-distinctFailureBias b| ∈ competingBiasErrors b S N :=
      ⟨d,⟨hd,fun j hj ↦ hp j (hj.trans_le ((le_max_left S T).trans hm)),m,hmN,hn⟩,rfl⟩
    have hne : (competingBiasErrors b S N).Nonempty := ⟨_,hmem⟩
    refine ⟨hne,le_csInf hne ?_,?_⟩
    · rintro u ⟨f,⟨hf,hs,j,hj,hj'⟩,rfl⟩
      have H : ∃ i, f i ≠ rokickiDigit i := ⟨j,hj'⟩
      let i := Nat.find H
      have hi : f i ≠ rokickiDigit i := Nat.find_spec H
      have hp' : ∀ n < i, f n = rokickiDigit n :=
        fun _ h ↦ not_not.mp (Nat.find_min H h)
      have hSi : S ≤ i := le_of_not_gt fun h ↦ hi (hs i h)
      by_cases hit : T ≤ i
      · have hr := (abs_le.mp (hT i hit f hf hp' hi)).1
        have he := optimalError_le_competing_binary hf ⟨j,hj,hj'⟩
        calc
          _ ≤ (c-q)*|binaryTail f 0-rokickiConstant| :=
            mul_le_mul_of_nonneg_left he (by linarith)
          _ ≤ _ := by dsimp only [c] at *; linarith
      · exact hsmall.le.trans ((optimalError_le_competing_binary hf
          ⟨i,lt_of_not_ge hit,hi⟩).trans (hS i hSi f hf hp' hi).1)
    · have hbdd : BddBelow (competingBiasErrors b S N) := by
        refine ⟨0,?_⟩
        rintro _ ⟨_,_,rfl⟩
        exact abs_nonneg _
      apply (csInf_le hbdd hmem).trans
      have hr := (abs_le.mp (hT m ((le_max_right S T).trans hm) d hd hp hn)).2
      rw [hx] at hr
      dsimp only [c]
      linarith
  constructor
  · filter_upwards [bounds 1 (by norm_num) le_rfl] with N h
    exact ⟨h.1,lt_of_lt_of_le (mul_pos (by linarith) (optimalError_pos N)) h.2.1⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let q := min (ε/2) 1
    have hq : 0 < q := lt_min (by linarith) zero_lt_one
    have hqε : q < ε := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [bounds q hq (min_le_right _ _)] with N h
    have h₁ := (le_div_iff₀ (optimalError_pos N)).mpr h.2.1
    have h₂ := (div_le_iff₀ (optimalError_pos N)).mpr h.2.2
    change dist _ c < ε
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

#print axioms measurementGapLaw_proof

end RokickiConstant.CrossBase
