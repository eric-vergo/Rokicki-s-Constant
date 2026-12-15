/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModTargets

/-! # Uniform short interval upper bound for every starting integer

The finite argument of PrimeTupleUpperBound is used at the level of
the survivor set, before restricting the anchor to primes. -/

open Finset Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod
open PrimeTupleSelberg

private theorem variance_lower {d r : ℕ} (hd : Squarefree d)
    (hgood : ∀ p ∈ d.primeFactors, r < p) :
    (r : ℝ) ^ d.primeFactors.card / d ≤ divisorVariance r d := by
  have hdcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  calc
    _ = ∏ p ∈ d.primeFactors, ((r : ℝ) / p) := by rw [prod_div_distrib, prod_const, hdcast]
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        · exact sub_pos.mpr (by exact_mod_cast hgood p hp)
        · exact sub_le_self _ (Nat.cast_nonneg _)

private theorem survivor_value (T : Finset ℕ) {d n : ℕ} (hpos : 0 < d) (hdn : d < n)
    (ht : ∀ a ∈ T, (n + a).Prime) : divisorWeight T d n = divisorVariance T.card d := by
  apply prod_congr rfl
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  let : Fact p.Prime := ⟨hprime⟩
  have hpn := (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hp).2.1).trans_lt hdn
  have hroot : tupleValue T (n : ZMod p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    change (n : ZMod p) + a ≠ 0
    rw [← Nat.cast_add]
    intro H
    have hdvd := (ZMod.natCast_eq_zero_iff (n+a) p).mp H
    exact (show p ≠ n + a by omega) ((Nat.prime_dvd_prime_iff_eq hprime (ht a ha)).mp hdvd)
  simp [primeWeight,hroot]

/-- The correlation sieve counts every integer start, with no primality
condition except at the actual translates. -/
theorem allStarts (T : Finset ℕ) {M Z : ℕ} (hZ : 0 < Z)
    (hloc : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      2 * T.card < p ∧ localCount T p p = T.card) (X : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ roughDenominator T.card M Z ≤ G ∧
      (((range X).filter fun n ↦ ∀ a ∈ T, (n+a).Prime).card : ℝ) ≤
        Z + 1 + X / G + ((Z:ℝ)+1)^4 / G^2 := by
  classical
  let D := (harmonicSupport M Z).filter Squarefree
  let S := (range X).filter fun n ↦ Z < n ∧ ∀ a ∈ T, (n+a).Prime
  let G := ∑ d ∈ D, divisorVariance T.card d
  have dprop {d} (hd : d ∈ D) := mem_filter.mp hd
  have drange {d} (hd : d ∈ D) := mem_Icc.mp (mem_filter.mp (dprop hd).1).1
  have hgood {d} (hd : d ∈ D) {p} (hp : p ∈ d.primeFactors) :
      2 * T.card < p ∧ localCount T p p = T.card := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    apply hloc p hprime
    intro h
    have hcop := (mem_filter.mp (dprop hd).1).2
    exact hprime.not_dvd_one ((Nat.coprime_iff_isRelPrime.mp hcop
      (Nat.mem_primeFactors.mp hp).2.1 h).dvd)
  have hvar {d} (hd : d ∈ D) := variance_lower (dprop hd).2
    (fun p hp ↦ lt_of_le_of_lt (by omega : T.card ≤ 2*T.card) (hgood hd hp).1)
  have hrough : roughDenominator T.card M Z ≤ G := sum_le_sum fun d hd ↦ hvar hd
  have hone : 1 ∈ D := by simp [D,harmonicSupport, show 1 ≤ Z by omega]
  have hG : 1 ≤ G := by
    have H := single_le_sum (f := divisorVariance T.card) (s := D)
      (fun d hd ↦ le_trans (by positivity) (hvar hd)) hone
    simpa [G,divisorVariance] using H
  refine ⟨G,hG,hrough,?_⟩
  have hS : S ⊆ range X := filter_subset _ _
  have hcor (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      ∑ n ∈ range X, divisorWeight T d n * divisorWeight T e n ≤
        (if d=e then (X:ℝ)*divisorVariance T.card d else 0) + (Z:ℝ)^2 := by
    have H := divisorWeight_correlation_of_localCount T (dprop hd).2 (dprop he).2
      (fun p hp ↦ (mem_union.mp hp).elim (hgood hd) (hgood he)) X
    apply H.trans
    apply add_le_add_right
    exact_mod_cast ((Nat.mul_le_mul (drange hd).2 (drange he).2).trans_eq (pow_two Z).symm)
  have H := square_sieve_bound D S X (divisorWeight T) (divisorVariance T.card) _ hS
    (fun n hn d hd ↦ survivor_value T (drange hd).1 ((drange hd).2.trans_lt (mem_filter.mp hn).2.1)
      (mem_filter.mp hn).2.2) hcor
  have hcount : ((range X).filter fun n ↦ ∀ a ∈ T, (n+a).Prime).card ≤ Z+1+S.card := by
    calc
      _ ≤ ((range (Z+1)) ∪ S).card := by
        apply card_le_card
        intro n hn
        obtain ⟨hnX,ht⟩ := (by simpa only [mem_filter] using hn :
          n ∈ range X ∧ ∀ a ∈ T, (n+a).Prime)
        by_cases h : n ≤ Z
        · exact mem_union_left _ (mem_range.mpr (by omega))
        · exact mem_union_right _ (mem_filter.mpr ⟨hnX, by omega, ht⟩)
      _ ≤ _ := by simpa using card_union_le (range (Z+1)) S
  have hD : D.card ≤ Z+1 := by
    apply (card_le_card (t := range (Z+1)) _).trans_eq (card_range _)
    exact fun d hd ↦ mem_range.mpr (by have := (drange hd).2; omega)
  have hD' : (D.card : ℝ) ≤ Z+1 := by exact_mod_cast hD
  have hZ' : (0:ℝ) ≤ Z := Nat.cast_nonneg _
  have hrem : (D.card : ℝ)^2 * (Z:ℝ)^2 ≤ ((Z:ℝ)+1)^4 := by
    calc
      _ ≤ ((Z:ℝ)+1)^2 * ((Z:ℝ)+1)^2 := by gcongr; linarith
      _ = _ := by ring
  have HG : (0:ℝ) < G := by linarith
  have hcardS : (S.card : ℝ) ≤ X/G + ((Z:ℝ)+1)^4/G^2 := by
    rw [← le_div_iff₀ (sq_pos_of_pos HG)] at H
    calc
      _ ≤ ((X:ℝ)*G + ((Z:ℝ)+1)^4)/G^2 :=
        H.trans (div_le_div_of_nonneg_right (add_le_add_right hrem _) (sq_nonneg _))
      _ = _ := by field_simp
  have hc : (((range X).filter fun n ↦ ∀ a ∈ T, (n+a).Prime).card : ℝ) ≤ Z+1+S.card := by
    exact_mod_cast hcount
  exact hc.trans (by linarith)

theorem translatesLaw_proof : translatesLaw := by
  let P (X : ℕ) (y : ℝ) := ∃ a : ℕ, y =
    (((range X).filter fun n ↦ (a+n).Prime).card:ℝ)
  have hh : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, P X y → y * log X ^ 1 / X ≤ C := by
    apply eventually_log_normalized_family (M := 2) one_pos (by decide)
    rintro X N hN _ ⟨a,rfl⟩
    have hl (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ 2) :
        2 * ({a} : Finset ℕ).card < p ∧ localCount {a} p p = ({a} : Finset ℕ).card := by
      let : Fact p.Prime := ⟨hp⟩
      have hp' : 2 < p := lt_of_le_of_ne hp.two_le (by rintro rfl; exact h (dvd_refl _))
      rw [localCount_prime]
      simp [hp']
    obtain ⟨G,hG,hd,hc⟩ := allStarts {a}
      (Z := (2*N)^1) (by positivity) hl X
    have ht := logarithmicDenominatorBound_proof 1 2 2 (2*N) N (by decide) (by decide)
      (by decide) (fun p hp h ↦ by rw [le_antisymm h hp.two_le]) le_rfl
    rw [card_singleton] at hd
    refine ⟨G,hG,by simpa only [Nat.cast_add,Nat.cast_one] using ht.trans hd,?_⟩
    simp only [mem_singleton,forall_eq,Nat.add_comm _ a] at hc
    exact hc.trans (add_le_add le_rfl
      (div_le_self (by positivity) (one_le_pow₀ hG)))
  obtain ⟨C,hC⟩ := hh
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with X hx hX a
  have hh := (hx _ ⟨a,rfl⟩).trans (le_max_right 1 C)
  rw [pow_one,div_le_iff₀ (by positivity)] at hh
  exact hh

end MovingMod

end RokickiConstant.GapModel
