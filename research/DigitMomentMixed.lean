/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitMomentSampling

/-! # Mixed moments in two successive limits -/

open Filter Topology Finset
namespace RokickiConstant.Angular.Raw

/-- First take arbitrarily many starts N, then arbitrarily many possible offsets M. -/
def scales : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

private noncomputable def mainPart (a : ℕ → ℝ) (J : Finset ℕ) (R k M N : ℕ) : ℝ :=
  (∑ g : Fin k → Fin M with Function.Injective g, avg (sample a J R g) N) / (M:ℝ)^k

private theorem injective_count (k M : ℕ) :
    #{g : Fin k → Fin M | Function.Injective g} = M.descFactorial k := by
  have hv := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin M))
  simpa [Fintype.card_subtype] using hv

private theorem remainder {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2)
    (J : Finset ℕ) (R k M N : ℕ) (hm : 0 < M) :
    |mixed a J R k M N - mainPart a J R k M N| ≤
      (1 - M.descFactorial k / (M:ℝ)^k) * 2^(J.card+k) := by
  let T := univ.filter (fun g : Fin k → Fin M ↦ Function.Injective g)
  have hc : T.card = M.descFactorial k := injective_count k M
  have ht : ((univ \ T).card : ℝ) = (M:ℝ)^k - M.descFactorial k := by
    rw [card_sdiff_of_subset (subset_univ _),hc,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,Nat.cast_sub (Nat.descFactorial_le_pow _ _),Nat.cast_pow]
  rw [sample_expand,mainPart,← sub_div,← sum_sdiff_eq_sub (subset_univ T),abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)^k)]
  have hh := sum_le_sum (s := univ \ T) fun g _ ↦ (sample_bounds ha J R g N).2
  rw [sum_const,nsmul_eq_mul,ht] at hh
  rw [abs_of_nonneg (sum_nonneg fun g _ ↦ (sample_bounds ha J R g N).1)]
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by field_simp)

private theorem main_limit {a : ℕ → ℝ} {J : Finset ℕ} {R k : ℕ}
    (hr : ∀ j ∈ J, j < R) (h : moment a (J.card+k)) (M : ℕ) :
    Tendsto (mainPart a J R k M) atTop (𝓝 (M.descFactorial k / (M:ℝ)^k)) := by
  have ht := (tendsto_finsetSum (univ.filter (fun g : Fin k → Fin M ↦ Function.Injective g))
    fun g hg ↦ sample_limit hr h (mem_filter.mp hg).2).div_const ((M:ℝ)^k)
  simp only [sum_const,nsmul_eq_mul,mul_one,injective_count] at ht
  exact ht

theorem mixed_limit {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 2)
    {J : Finset ℕ} {R k : ℕ} (hr : ∀ j ∈ J, j < R) (h : moment a (J.card+k)) :
    Tendsto (fun p ↦ mixed a J R k p.1 p.2) scales (𝓝 1) := by
  have hz : ∀ᶠ M : ℕ in atTop, (M:ℝ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    positivity
  have ht : Tendsto (fun M : ℕ ↦ (M.descFactorial k:ℝ)/(M:ℝ)^k) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)
  have he := (ht.const_sub 1).mul_const ((2:ℝ)^(J.card+k))
  rw [sub_self,zero_mul] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  unfold scales
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp ht (ε/3) (by positivity),
    he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with M hM hh hu
  filter_upwards [Metric.tendsto_nhds.mp (main_limit hr h M) (ε/3) (by positivity)] with N hN
  have hb := remainder ha J R k M N hM
  rw [← Real.dist_eq] at hb
  exact (dist_triangle4 (mixed a J R k M N) (mainPart a J R k M N) (M.descFactorial k / (M:ℝ)^k) 1).trans_lt (show _ < ε from by
    exact (add_lt_add (add_lt_add (hb.trans_lt hu) hN) hh).trans_eq (by ring))

end RokickiConstant.Angular.Raw
