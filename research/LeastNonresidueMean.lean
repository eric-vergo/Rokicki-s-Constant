/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueMeanTargets

/-! # Bounded sections and uniform tails for the least quadratic nonresidue -/

open Finset Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueMeanTargets

private def population (X : ℕ) := (range X).filter fun p ↦ p.Prime ∧ 2 < p

private theorem mean_sub (f g : ℕ → ℝ) (X : ℕ) :
    mean (fun r ↦ f r - g r) X = mean f X - mean g X := by
  simp [mean, sum_sub_distrib, sub_div]

private theorem mean_mono_on {X : ℕ} {f g : ℕ → ℝ}
    (h : ∀ p ∈ population X, f (leastNonresidue p) ≤ g (leastNonresidue p)) :
    mean f X ≤ mean g X :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem sectionValue_le (k r : ℕ) : sectionValue k r ≤ r := by
  unfold sectionValue
  split <;> first | omega | exact Nat.mod_le ..

private theorem sectionValue_mono {k l : ℕ} (h : k ≤ l) (r : ℕ) :
    sectionValue k r ≤ sectionValue l r := by
  simp only [sectionValue]
  split <;> try rfl
  calc r % 2 ^ k = (r % 2 ^ l) % 2 ^ k := (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)).symm
       _ ≤ _ := Nat.mod_le ..

private theorem sectionValue_eq {k r : ℕ} (h : r < 2 ^ k) : sectionValue k r = r := by
  simp [sectionValue, Nat.mod_eq_of_lt h]
  grind

/-- The limiting mean of the section is the weighted sum of the section values at the primes. -/
private theorem section_tsum (k : ℕ) :
    ∑' n, (sectionValue k (Nat.nth Nat.Prime n) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) =
      ErdosPrimeSeries.bitSection k := by
  let f (n : ℕ) : ℝ := sectionValue k (Nat.nth Nat.Prime n) * (1 / 2 : ℝ) ^ (n + 1)
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) _ ErdosPrimeSeries.summable_primeSeries
    intro n
    dsimp [f]
    rw [one_div_pow, ← div_eq_mul_one_div]
    gcongr
    exact_mod_cast sectionValue_le k _
  have hf (n : ℕ) : f (n + 1) = ((oddPrime n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1) / 2 := by
    have hn : oddPrime n ≠ 2 := by
      have h := oddPrime_strictMono.monotone (Nat.zero_le n)
      rw [oddPrime_zero] at h
      omega
    change (sectionValue k (oddPrime n) : ℝ) * _ = _
    simp [sectionValue, hn, pow_succ (2 : ℝ) (n + 1), div_eq_mul_inv, mul_comm, mul_assoc]
  change ∑' n, f n = _
  rw [hs.tsum_eq_zero_add, tsum_congr hf, tsum_div_const]
  norm_num [f, sectionValue, ErdosPrimeSeries.bitSection, Nat.nth_prime_zero_eq_two]

private theorem mean_indicator (B : ℕ → Prop) [DecidablePred B] (X : ℕ) :
    mean (fun r ↦ if B r then 1 else 0) X =
      (PNT.primeCount (fun p ↦ 2 < p ∧ B (leastNonresidue p)) X : ℝ) / PNT.primeCount (2 < ·) X := by
  classical
  unfold mean PNT.primeCount
  simp [Finset.sum_boole, Finset.filter_filter, and_assoc]

/-- A bounded section is a finite sum of events about the genuine least nonsquare. -/
theorem sectionMean_proof : sectionMean := by
  classical
  intro k
  let J := range (2 ^ k + 3)
  let v := sectionValue k
  let mass (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hv (r : ℕ) : v r ∈ J := by
    simp only [v, sectionValue, J, mem_range]
    split <;> first | omega | have := Nat.mod_lt r (by positivity : 0 < 2 ^ k); omega
  have hterm (a : ℕ) : Summable fun n ↦ if v (Nat.nth Nat.Prime n) = a then mass n else 0 := by
    have hs : Summable mass := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).mul_right (1/2) |>.congr (fun n ↦ by simp [mass, pow_succ])
    apply Summable.of_nonneg_of_le _ _ hs
    · intro n; have hm : 0 ≤ mass n := by dsimp [mass]; positivity
      split <;> positivity
    · intro n; split <;> first | exact le_rfl | dsimp [mass]; positivity
  have ha (a : ℕ) (_ : a ∈ J) := (PNT.tendsto_leastNonresidue (fun r ↦ v r = a)).const_mul (a : ℝ)
  have H := tendsto_finsetSum J ha
  have havg (X : ℕ) :
      ∑ a ∈ J, (a : ℝ) * mean (fun r ↦ if v r = a then 1 else 0) X = mean (fun r ↦ (v r : ℝ)) X := by
    unfold mean
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro p _
    simp [mul_ite, hv]
  have hlim : ∑ a ∈ J, (a : ℝ) * ∑' n, (if v (Nat.nth Nat.Prime n) = a then mass n else 0) =
      ErdosPrimeSeries.bitSection k := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun a _ ↦ (hterm a).mul_left _)]
    rw [← section_tsum]
    apply tsum_congr
    intro n
    simp [mul_ite, hv, v, mass]
  rw [← hlim]
  apply H.congr
  intro X
  rw [← havg X]
  apply sum_congr rfl
  intro a _
  exact congrArg ((a : ℝ) * ·) (mean_indicator (fun r ↦ v r = a) X).symm

/-- The finite sections establish the lower half of the full mean theorem unconditionally. -/
theorem eventuallyLower_proof : eventuallyLower := by
  intro ε hε
  have hel : ∀ᶠ k : ℕ in atTop, ErdosPrimeSeries.primeSeries - ε / 2 < ErdosPrimeSeries.bitSection k :=
    ErdosPrimeSeries.tendsto_bitSection (lt_mem_nhds (sub_lt_self _ (by linarith : 0 < ε / 2)))
  obtain ⟨k, hk⟩ := hel.exists
  filter_upwards [sectionMean_proof k (lt_mem_nhds
    (show ErdosPrimeSeries.bitSection k - ε / 2 < ErdosPrimeSeries.bitSection k by linarith))] with X hX
  have hm := mean_mono_on (X := X) (f := fun r ↦ (sectionValue k r : ℝ)) (g := Nat.cast)
    (fun p _ ↦ by exact_mod_cast sectionValue_le k (leastNonresidue p))
  dsimp at hk hX
  linarith

/-- Uniform integrability of the discarded bits is equivalent to the full mean formula. -/
theorem fullMean_iff_uniformTail : fullMean ↔ uniformTail := by
  constructor
  · intro h ε hε
    have hel : ∀ᶠ k : ℕ in atTop, ErdosPrimeSeries.primeSeries - ε < ErdosPrimeSeries.bitSection k :=
      ErdosPrimeSeries.tendsto_bitSection (lt_mem_nhds (sub_lt_self _ hε))
    obtain ⟨k, hk⟩ := hel.exists
    change ErdosPrimeSeries.primeSeries - ε < ErdosPrimeSeries.bitSection k at hk
    have ht := h.sub (sectionMean_proof k)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht (gt_mem_nhds
      (show ErdosPrimeSeries.primeSeries - ErdosPrimeSeries.bitSection k < ε by linarith)))
    refine ⟨max N k, fun l hl X ↦ ?_⟩
    by_cases hX : N ≤ X
    · rw [mean_sub]
      have hmono := mean_mono_on (X := X) (f := fun r ↦ (sectionValue k r : ℝ))
        (g := fun r ↦ (sectionValue l r : ℝ)) (fun p _ ↦ by
          exact_mod_cast sectionValue_mono (show k ≤ l by omega) (leastNonresidue p))
      have := hN X hX
      dsimp at this
      linarith
    · have hz : mean (fun r ↦ (r : ℝ) - sectionValue l r) X = 0 := by
        simp only [mean]
        rw [sum_eq_zero (fun p hp ↦ ?_), zero_div]
        obtain ⟨hpX, hprime, hp₂⟩ := (by simpa [mem_filter, mem_range, and_assoc] using hp :
          p < X ∧ p.Prime ∧ 2 < p)
        let _ : Fact p.Prime := ⟨hprime⟩
        have hr := leastNonresidue_lt (p := p) (by omega)
        have hb : l < 2 ^ l := Nat.lt_two_pow_self
        rw [sectionValue_eq (by omega), sub_self]
      rwa [hz]
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨K, hK⟩ := h (ε / 3) (by linarith)
    obtain ⟨k, hk, hs⟩ := ((eventually_ge_atTop K).and
      (Metric.tendsto_nhds.1 ErdosPrimeSeries.tendsto_bitSection (ε / 3) (by linarith))).exists
    filter_upwards [Metric.tendsto_nhds.1 (sectionMean_proof k) (ε / 3) (by linarith)] with X he
    have htail := hK k hk X
    rw [mean_sub] at htail
    have hm := mean_mono_on (X := X) (f := fun r ↦ (sectionValue k r : ℝ)) (g := Nat.cast)
      (fun p _ ↦ by exact_mod_cast sectionValue_le k (leastNonresidue p))
    rw [Real.dist_eq, abs_lt] at he hs ⊢
    constructor <;> linarith

/-- Discharges the original conditional target using the established bounded sections. -/
theorem meanCriterion_proof : meanCriterion := fun _ ↦ fullMean_iff_uniformTail

/-- At each cutoff a second moment controls the entire section error with factor 2⁻ᵏ. -/
theorem mean_discard_le_secondMoment (k X : ℕ) :
    mean (fun r ↦ (r : ℝ) - sectionValue k r) X ≤ mean (fun r ↦ (r : ℝ) ^ 2) X / (2 : ℝ) ^ k := by
  have h (r : ℕ) : (r : ℝ) - sectionValue k r ≤ (r : ℝ) ^ 2 / 2 ^ k := by
    by_cases hr : r < 2 ^ k
    · rw [sectionValue_eq hr, sub_self]
      positivity
    · have hb : (2 : ℝ) ^ k ≤ r := by exact_mod_cast Nat.le_of_not_gt hr
      have hp : 0 < (2 : ℝ) ^ k := by positivity
      have hs : 0 ≤ (sectionValue k r : ℝ) := by positivity
      apply (le_div_iff₀ hp).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ r by positivity),
        mul_nonneg hs hp.le]
  refine (mean_mono_on (X := X) (g := fun r ↦ (r : ℝ) ^ 2 / 2 ^ k) (fun p _ ↦ h (leastNonresidue p))).trans_eq ?_
  simp only [mean, ← sum_div]
  ring

/-- An eventual second-moment bound is sufficient; finite early cutoffs are unrestricted. -/
theorem fullMean_of_eventually_bounded_secondMoment {C : ℝ}
    (hC : ∀ᶠ X in atTop, mean (fun r ↦ (r : ℝ) ^ 2) X ≤ C) : fullMean := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hz : Tendsto (fun k : ℕ ↦ C / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num)).const_mul C
  have he : ∀ᶠ k : ℕ in atTop, C / (2 : ℝ) ^ k < ε / 3 := hz (gt_mem_nhds (show 0 < ε / 3 by linarith))
  obtain ⟨k, hk, hs⟩ := (he.and (Metric.tendsto_nhds.1 ErdosPrimeSeries.tendsto_bitSection
    (ε / 3) (by linarith))).exists
  filter_upwards [hC, Metric.tendsto_nhds.1 (sectionMean_proof k) (ε / 3) (by linarith)] with X hX hx
  have hb := (mean_discard_le_secondMoment k X).trans
    (div_le_div_of_nonneg_right hX (by positivity : 0 ≤ (2 : ℝ) ^ k))
  rw [mean_sub] at hb
  have hm := mean_mono_on (X := X) (f := fun r ↦ (sectionValue k r : ℝ)) (g := Nat.cast)
    (fun p _ ↦ by exact_mod_cast sectionValue_le k (leastNonresidue p))
  rw [Real.dist_eq, abs_lt] at hx hs ⊢
  constructor <;> linarith

/-- Mean restricted to odd prime moduli at which two is a square. -/
noncomputable def eligibleMean (X : ℕ) : ℝ := by
  classical
  let E := (population X).filter fun p ↦ 2 < leastNonresidue p
  exact (∑ p ∈ E, (leastNonresidue p : ℝ)) / #E

private def twoIndicator (r : ℕ) : ℝ := if r = 2 then 1 else 0

private theorem twoFrequency : Tendsto (mean twoIndicator) atTop (𝓝 (1 / 2 : ℝ)) := by
  have he := PNT.tendsto_leastNonresidue (fun r ↦ r = 2)
  have h : (∑' n : ℕ, if Nat.nth Nat.Prime n = 2 then (1 / 2 : ℝ) ^ (n + 1) else 0) = 1 / 2 := by
    rw [tsum_eq_single 0]
    · norm_num [Nat.nth_prime_zero_eq_two]
    · intro n hn
      have hp : Nat.nth Nat.Prime n ≠ 2 := by
        rw [← Nat.nth_prime_zero_eq_two]
        exact (Nat.nth_injective Nat.infinite_setOfPred_prime).ne hn
      simp [hp]
  rw [h] at he
  exact he.congr fun X ↦ (mean_indicator (· = 2) X).symm

private theorem mean_congr_on {X : ℕ} {f g : ℕ → ℝ}
    (h : ∀ p ∈ population X, f (leastNonresidue p) = g (leastNonresidue p)) :
    mean f X = mean g X :=
  le_antisymm (mean_mono_on fun p hp ↦ (h p hp).le) (mean_mono_on fun p hp ↦ (h p hp).ge)

private theorem two_le_on {X p : ℕ} (hp : p ∈ population X) : 2 ≤ leastNonresidue p := by
  obtain ⟨_, hpr, h₂⟩ := (by simpa [population, and_assoc] using hp : p < X ∧ p.Prime ∧ 2 < p)
  let _ : Fact p.Prime := ⟨hpr⟩
  exact two_le_leastNonresidue (by omega)

private theorem eligibleMean_eq {X : ℕ} (hX : 4 ≤ X) :
    eligibleMean X = (mean Nat.cast X - 2 * mean twoIndicator X) / (1 - mean twoIndicator X) := by
  classical
  let P := population X
  have hP : (P.card : ℝ) ≠ 0 := by
    have : 3 ∈ P := by simp [P, population, Nat.prime_three, show 3 < X by omega]
    exact_mod_cast (card_pos.mpr ⟨3, this⟩).ne'
  have hnum : mean (fun r ↦ if 2 < r then (r : ℝ) else 0) X = mean Nat.cast X - 2 * mean twoIndicator X := by
    rw [← show mean (fun r ↦ 2 * twoIndicator r) X = 2 * mean twoIndicator X by
      simp only [mean, ← Finset.mul_sum, mul_div_assoc]]
    rw [← mean_sub]
    apply mean_congr_on
    intro p hp
    have := two_le_on hp
    by_cases h : leastNonresidue p = 2
    · simp [h, twoIndicator]
    · simp [h, twoIndicator, show 2 < leastNonresidue p by omega]
  have hden : mean (fun r ↦ if 2 < r then 1 else 0) X = 1 - mean twoIndicator X := by
    have hone : mean (fun _ ↦ 1) X = 1 := by
      change (∑ _p ∈ P, (1 : ℝ)) / P.card = 1
      simp [hP]
    refine Eq.trans ?_ (congrArg (· - mean twoIndicator X) hone)
    rw [← mean_sub]
    apply mean_congr_on
    intro p hp
    have := two_le_on hp
    by_cases h : leastNonresidue p = 2
    · simp [h, twoIndicator]
    · simp [h, twoIndicator, show 2 < leastNonresidue p by omega]
  rw [← hnum, ← hden]
  let E := P.filter fun p ↦ 2 < leastNonresidue p
  change (∑ p ∈ E, (leastNonresidue p : ℝ)) / E.card =
    ((∑ p ∈ P, if 2 < leastNonresidue p then (leastNonresidue p : ℝ) else 0) / P.card) /
    ((∑ p ∈ P, if 2 < leastNonresidue p then (1 : ℝ) else 0) / P.card)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp [E, div_div_div_cancel_right₀ hP]

/-- Half the odd primes have least nonresidue two. The complementary conditional mean
therefore tends to twice the full mean minus two. -/
theorem tendsto_eligibleMean (h : fullMean) :
    Tendsto eligibleMean atTop (𝓝 (2 * (ErdosPrimeSeries.primeSeries - 1))) := by
  have he := (h.sub (twoFrequency.const_mul 2)).div
    (tendsto_const_nhds.sub twoFrequency) (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0)
  convert he.congr' ((eventually_ge_atTop 4).mono (fun X hX ↦ (eligibleMean_eq hX).symm)) using 2
  ring

/-- The classical quadratic moment formula, in the strict-cutoff odd-prime normalization. -/
def secondMomentLaw : Prop := Tendsto (mean (fun r ↦ (r : ℝ) ^ 2)) atTop
  (𝓝 (∑' n : ℕ, (Nat.nth Nat.Prime n : ℝ) ^ 2 / 2 ^ (n + 1)))

/-- Both populations' first moments from the published quadratic moment formula. -/
theorem means_of_secondMomentLaw (h : secondMomentLaw) :
    fullMean ∧ Tendsto eligibleMean atTop (𝓝 (2 * (ErdosPrimeSeries.primeSeries - 1))) := by
  let c := ∑' n : ℕ, (Nat.nth Nat.Prime n : ℝ) ^ 2 / 2 ^ (n + 1)
  have he : ∀ᶠ X : ℕ in atTop, mean (fun r ↦ (r : ℝ) ^ 2) X < c + 1 :=
    h (gt_mem_nhds (show c < c + 1 by linarith))
  have hm := fullMean_of_eventually_bounded_secondMoment (he.mono fun _ hh ↦ hh.le)
  exact ⟨hm, tendsto_eligibleMean hm⟩

end RokickiConstant.LeastNonresidueMeanTargets

#print axioms RokickiConstant.LeastNonresidueMeanTargets.sectionMean_proof
#print axioms RokickiConstant.LeastNonresidueMeanTargets.eventuallyLower_proof
#print axioms RokickiConstant.LeastNonresidueMeanTargets.fullMean_iff_uniformTail
#print axioms RokickiConstant.LeastNonresidueMeanTargets.fullMean_of_eventually_bounded_secondMoment
#print axioms RokickiConstant.LeastNonresidueMeanTargets.tendsto_eligibleMean

#print axioms RokickiConstant.LeastNonresidueMeanTargets.means_of_secondMomentLaw
