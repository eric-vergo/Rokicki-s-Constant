/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeGapDensity

/-! # Logarithmic rarity from a fixed prime-tuple sieve bound -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.PrimeGapDensity
open PNT ErdosTailOrbit

/-- No prime divides at least one translate at every starting integer. -/
def Admissible (T : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ z : ℕ, ∀ a ∈ T, ¬ q ∣ z + a

/-- Fixed-tuple upper sieve in normalized form. Both constants and the threshold
may depend on the tuple. All tuples contain zero, which anchors the starting prime. -/
def fixedTupleUpperSieve : Prop := ∀ T : Finset ℕ, 0 ∈ T → Admissible T → ∃ C : ℝ,
  ∀ᶠ X : ℕ in atTop, (primeCount (fun p ↦ ∀ a ∈ T, (p + a).Prime) X : ℝ) *
    log X ^ T.card / X ≤ C

/-- Fixed real B and fixed k have their own constant. -/
def boundedGapSieveRate : Prop := ∀ (B : ℝ) (k : ℕ), ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
  (primeCount (boundedStarts B) X : ℝ) * log X ^ (k + 1) / X ≤ C

private theorem tuple_bound (sieve : fixedTupleUpperSieve) (T : Finset ℕ) (hT : 0 ∈ T) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, (primeCount (fun p ↦ ∀ a ∈ T, (p + a).Prime) X : ℝ) *
      log X ^ T.card / X ≤ C := by
  by_cases ha : Admissible T
  · exact sieve T hT ha
  · simp only [Admissible, not_forall, not_exists] at ha
    obtain ⟨q, hq, h⟩ := ha
    have hcount (X : ℕ) : primeCount (fun p ↦ ∀ a ∈ T, (p + a).Prime) X ≤ q + 1 := by
      classical
      unfold primeCount
      refine (card_le_card (t := range (q + 1)) ?_).trans_eq (card_range _)
      intro p hp
      obtain ⟨_, _, hp⟩ := (by simpa [and_assoc] using hp : p < X ∧ p.Prime ∧ ∀ a ∈ T, (p + a).Prime)
      obtain ⟨a, ha, hdiv⟩ := h p
      have hhit : q ∣ p + a := by tauto
      have he := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp hhit
      exact mem_range.mpr (by omega)
    have hlim : Tendsto (fun X : ℕ ↦ log X ^ T.card / X) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((isLittleO_log_rpow_rpow_atTop (T.card : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
    refine ⟨q + 1, ?_⟩
    have hsmall : ∀ᶠ X : ℕ in atTop, log X ^ T.card / X ≤ 1 :=
      hlim.eventually_le_const (by norm_num)
    filter_upwards [hsmall, eventually_ge_atTop 1] with X hx hX
    rw [mul_div_assoc]
    apply (mul_le_mul (show (primeCount _ X : ℝ) ≤ q + 1 by exact_mod_cast hcount X) hx
      (div_nonneg (pow_nonneg (log_nonneg (by exact_mod_cast hX)) _) X.cast_nonneg) (by positivity)).trans_eq
    ring

/-- The actual first k+1 primes from a bounded start supply a fixed-size tuple
inside the span; no intermediate primes are discarded. -/
private theorem exists_tuple {p : ℕ} {B : ℝ} (hb : boundedStarts B p) (k : ℕ) :
    ∃ T ∈ powersetCard (k + 1) (range (⌊(2 : ℝ) ^ k * B⌋₊ + 1)), 0 ∈ T ∧
      ∀ a ∈ T, (p + a).Prime := by
  classical
  obtain ⟨n, rfl, hn⟩ := hb
  let p₀ := Nat.nth Nat.Prime n
  let shift (j : ℕ) := Nat.nth Nat.Prime (n + j) - p₀
  let U := range (k + 1)
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlo (j : ℕ) : p₀ ≤ Nat.nth Nat.Prime (n + j) := inc.monotone (by omega)
  have hs : StrictMono shift := by
    intro a b hab
    have he : Nat.nth Nat.Prime (n + a) < Nat.nth Nat.Prime (n + b) := inc (Nat.add_lt_add_left hab n)
    dsimp [shift]
    have := hlo a
    omega
  have hb := GapWheelTargets.spanBound_proof n k B hn
  have hend : shift k ≤ ⌊(2 : ℝ) ^ k * B⌋₊ := by
    apply Nat.le_floor
    simpa [shift, Nat.cast_sub (hlo k), p₀] using hb
  refine ⟨U.image shift, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hj' := mem_range.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((hs.monotone (by omega : j ≤ k)).trans hend))
  · rw [card_image_of_injective _ hs.injective, card_range]
  · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [shift, p₀]⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    change Nat.Prime (p₀ + (Nat.nth Nat.Prime (n + j) - p₀))
    rw [Nat.add_sub_of_le (hlo j)]
    exact Nat.prime_nth_prime _

/-- The fixed-tuple sieve suffices; no uniformity as k or the offsets grow is assumed. -/
theorem boundedGapSieveRate_of_fixedTupleUpperSieve (sieve : fixedTupleUpperSieve) :
    boundedGapSieveRate := by
  classical
  intro B k
  let J := (powersetCard (k + 1) (range (⌊(2 : ℝ) ^ k * B⌋₊ + 1))).filter (0 ∈ ·)
  let Q (T : Finset ℕ) (p : ℕ) := ∀ a ∈ T, (p + a).Prime
  have hJ (T : Finset ℕ) (hT : T ∈ J) : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
      (primeCount (Q T) X : ℝ) * log X ^ (k + 1) / X ≤ C := by
    have hm := mem_filter.mp hT
    have hc := (mem_powersetCard.mp hm.1).2
    simpa [Q, hc] using tuple_bound sieve T hm.2
  choose C hC using hJ
  refine ⟨∑ t ∈ J.attach, C t.val t.property, ?_⟩
  have hg : ∀ᶠ X : ℕ in atTop, ∀ t : J, (primeCount (Q t.val) X : ℝ) * log X ^ (k + 1) / X ≤ C t.val t.property :=
    eventually_all.2 (fun t ↦ hC t.val t.property)
  filter_upwards [hg, eventually_ge_atTop 1] with X hx hX
  have hcount := primeCount_le_add (P := boundedStarts B) (Q := fun p ↦ ∃ t ∈ J, Q t p)
    ∅ (fun p _ _ hp ↦ by
      obtain ⟨t, ht, hzero, htp⟩ := exists_tuple hp k
      exact ⟨t, mem_filter.mpr ⟨ht, hzero⟩, htp⟩) X
  simp only [card_empty, add_zero] at hcount
  have h := hcount.trans (primeCount_exists_le J Q X)
  have hc : (primeCount (boundedStarts B) X : ℝ) ≤ ∑ t ∈ J, (primeCount (Q t) X : ℝ) := by exact_mod_cast h
  have hr : 0 ≤ log X ^ (k + 1) / X :=
    div_nonneg (pow_nonneg (log_nonneg (by exact_mod_cast hX)) _) X.cast_nonneg
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_right hc hr).trans
  rw [sum_mul, ← sum_attach J (fun t ↦ (primeCount (Q t) X : ℝ) * (log X ^ (k + 1) / X))]
  exact sum_le_sum (fun t _ ↦ by simpa [mul_div_assoc] using hx t)

end RokickiConstant.PrimeGapDensity
#print axioms RokickiConstant.PrimeGapDensity.boundedGapSieveRate_of_fixedTupleUpperSieve
