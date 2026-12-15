/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorParityBasics
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.PSeries

/-! # Existence of an aligned fair binary source by pairwise orthogonality -/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped symmDiff ENNReal
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

private theorem interpolate_sq {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    (h : Tendsto (fun n : ℕ ↦ ((∑ m ∈ range (n^2), f m) / (n:ℝ)^2)^2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ m ∈ range n, f m) / n) atTop (𝓝 0) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (k^2)] with n hn
    exact Nat.le_sqrt'.mpr hn
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (h.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity))),
    ht.eventually ((tendsto_const_div_atTop_nhds_zero_nat 2).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity)))] with N hn hs hc
  let n := N.sqrt
  have h₁ : (n:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have h₂ : ((N-n^2:ℕ):ℝ) ≤ 2*n := by
    have hu := Nat.sqrt_le_add N
    rw [← sq] at hu
    exact_mod_cast (show N-n^2 ≤ 2*n by unfold n; omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < (N:ℝ) := (sq_pos_of_pos hn').trans_le h₁
  have hw : |(∑ m ∈ range (n^2), f m) / (n:ℝ)^2| < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    exact hs
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_lt_iff₀ (by positivity)] at hw
  have hy : |∑ j ∈ range (N-n^2), f (n^2+j)| ≤ 2*n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ hf _).trans ?_)
    simpa using h₂
  change 2/(n:ℝ) < ε/2 at hc
  have hz : 2*(n:ℝ) < ε/2*n^2 := by
    rw [sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hn').mp hc) hn'
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le (Nat.sqrt_le' N),sum_range_add]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hw (hy.trans_lt hz)).trans_le
    (by nlinarith [mul_le_mul_of_nonneg_left h₁ he.le]))

private theorem orthogonal_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (f n)) (hf : ∀ n ω, |f n ω| = 1)
    (ho : ∀ i j, i ≠ j → ∫ ω, f i ω * f j ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, f m ω) / N) atTop (𝓝 0) := by
  let g (n : ℕ) (ω : Ω) := ((∑ m ∈ range (n^2), f m ω) / (n:ℝ)^2)^2
  have hprod (i j : ℕ) : Integrable (fun ω ↦ f i ω * f j ω) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ ?_)
    simp [Real.norm_eq_abs,hf]
  have hmean (i j : ℕ) : ∫ ω, f i ω * f j ω ∂μ = if i=j then 1 else 0 := by
    split
    · rename_i h
      subst j
      simp [← sq,← sq_abs (f _ _),hf]
    · exact ho _ _ ‹_›
  have he (n : ℕ) (ω : Ω) : g n ω =
      (∑ i ∈ range (n^2), ∑ j ∈ range (n^2), f i ω * f j ω) / ((n:ℝ)^2)^2 := by
    unfold g
    rw [div_pow,sq (∑ _ ∈ range _, _),sum_mul]
    simp only [mul_sum]
  have hi (n : ℕ) : Integrable (g n) μ := by
    simp_rw [show g n = _ from funext (he n)]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hprod i j).div_const _
  have hv (n : ℕ) : ∫ ω, g n ω ∂μ = 1/(n:ℝ)^2 := by
    simp_rw [he]
    rw [integral_div,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod i j)]
    have hrow (i) (hu : i ∈ range (n^2)) :
        ∫ ω, (∑ j ∈ range (n^2), f i ω * f j ω) ∂μ = 1 := by
      rw [integral_finsetSum _ (fun j _ ↦ hprod i j)]
      simp_rw [hmean]
      rw [sum_ite_eq,ite_eq_left hu]
    rw [sum_congr rfl hrow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow]
    by_cases h : n = 0
    · simp [h]
    · field_simp
  have hg (n) : Measurable (g n) := by unfold g; fun_prop
  have h₀ (n ω) : 0 ≤ g n ω := sq_nonneg _
  have hu : ∫⁻ ω, ∑' n, ENNReal.ofReal (g n ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hg n).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall (h₀ _)),hv]
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top (by fun_prop) hu] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  simp only [ENNReal.toReal_ofReal (h₀ _ _)] at hsum
  exact interpolate_sq (fun i ↦ (hf i ω).le) hsum.tendsto_atTop_zero

private noncomputable def asBit (z : ℝ) : Bit := if z = 1 then 0 else 1

theorem blockSourceLaw_proof : blockSourceLaw := by
  intro s hs
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨Ω,m,μ,X,hm,hX,hi,hμ⟩ := exists_iid ℕ (bernoulliMeasure (1:ℝ) (-1) p)
  let d (ω : Ω) (n : ℕ) := asBit (X n ω)
  let a (z : ℝ) := sign (asBit z)
  have ha : Measurable a := by
    have he : a = fun z ↦ if z = 1 then (1:ℝ) else -1 := by
      funext z
      by_cases h : z = 1 <;> simp [a,asBit,sign,h]
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  have he (I : Finset ℕ) (hI : I.Nonempty) : ∫ ω, character (d ω) I 0 ∂μ = 0 := by
    have hind := hi.precomp (show Function.Injective (fun i : I ↦ i.val) from Subtype.val_injective)
    have ht := hind.integral_fun_prod_comp (f := fun _ ↦ a)
      (fun i ↦ (hm i.val).aemeasurable) (fun _ ↦ ha.aestronglyMeasurable)
    have hz (i : I) : ∫ ω, a (X i.val ω) ∂μ = 0 := by
      change ∫ ω, (a ∘ X i.val) ω ∂μ = 0
      rw [(hX i.val).integral_comp ha.aestronglyMeasurable,integral_bernoulliMeasure]
      norm_num [p,a,asBit,sign]
    simp_rw [hz] at ht
    rw [prod_const,card_univ,Fintype.card_coe,zero_pow (card_pos.mpr hI).ne'] at ht
    simp only [character,Nat.zero_add]
    simp_rw [← prod_coe_sort I (fun i ↦ sign (d _ i))]
    exact ht
  have hu : ∀ᵐ ω ∂μ, blockNormal s (d ω) := by
    simp only [blockNormal,ae_all_iff]
    intro I hI
    let f i ω := character (d ω) I (s*i)
    apply orthogonal_ae f
    · intro i
      exact Finset.measurable_fun_prod _ fun j _ ↦ ha.comp (hm (s*i+j))
    · intro i ω
      exact abs_character _ _ _
    · intro i j hij
      have hne := shift_distinct hI (show s*i ≠ s*j from
        fun h ↦ hij (Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) h))
      refine Eq.trans ?_ (he _ hne)
      apply integral_congr_ae
      filter_upwards with ω
      unfold f
      rw [← Nat.zero_add (s*i),← Nat.zero_add (s*j),character_shift,character_shift,
        character_mul,Nat.zero_add,Nat.zero_add]
  obtain ⟨ω,hω⟩ := hu.exists
  exact ⟨d ω,hω⟩

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.blockSourceLaw_proof
