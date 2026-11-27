/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWheelTargets
import RokickiConstantPNT.LeastNonresidue
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # Fixed shifts and the relative density of bounded weighted prime-gap tails -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.PrimeGapDensity

open PNT ErdosTailOrbit

/-- The count below X is over starting primes p, with the gap tail indexed by the
unique zero-based prime index. -/
def boundedStarts (B : ℝ) (p : ℕ) : Prop :=
  ∃ n, Nat.nth Nat.Prime n = p ∧ gapTail n ≤ B

/-- Prime shifts fixed while the cutoff grows. -/
def pairDensityZero : Prop := ∀ h : ℕ, 0 < h → HasPrimeDensity (fun p ↦ (p + h).Prime) 0

/-- Relative density among all prime starts, with the same strict cutoff in both counts. -/
def boundedGapDensityZero : Prop := ∀ B : ℝ,
  Tendsto (fun X ↦ (primeCount (boundedStarts B) X : ℝ) / primeCount (fun _ ↦ True) X)
    atTop (𝓝 0)

private theorem density_congr {P Q : ℕ → Prop} {a : ℝ} (hp : HasPrimeDensity P a)
    (h : ∀ p, p.Prime → (P p ↔ Q p)) : HasPrimeDensity Q a :=
  hp.congr_finite ∅ (fun p hpr _ ↦ h p hpr)

private theorem density_diff {P Q : ℕ → Prop} {a b : ℝ}
    (hp : HasPrimeDensity P a) (hq : HasPrimeDensity (fun p ↦ P p ∧ Q p) b) :
    HasPrimeDensity (fun p ↦ P p ∧ ¬ Q p) (a - b) := by
  classical
  have hc (X) : primeCount (fun p ↦ P p ∧ Q p) X + primeCount (fun p ↦ P p ∧ ¬ Q p) X =
      primeCount P X := by
    simpa [primeCount, filter_filter, and_assoc] using
      card_filter_add_card_filter_not (s := (range X).filter (fun p ↦ p.Prime ∧ P p)) (p := Q)
  apply (hp.sub hq).congr
  intro X
  have he : (primeCount (fun p ↦ P p ∧ Q p) X : ℝ) + primeCount (fun p ↦ P p ∧ ¬ Q p) X =
      primeCount P X := by exact_mod_cast hc X
  rw [← he]
  ring

private theorem divisible_shift_density {d h : ℕ} (hd : 0 < d) (hc : h.Coprime d) :
    HasPrimeDensity (fun p ↦ d ∣ p + h) (1 / d.totient) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let a : ZMod d := -(h : ZMod d)
  have ha : a.val.Coprime d := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).neg)
  refine density_congr (hasPrimeDensity_mod hd ha a.val_lt) (fun p _ ↦ ?_)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  change p % d = a.val ↔ (p : ZMod d) + h = 0
  rw [← Nat.mod_eq_of_lt a.val_lt, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  exact eq_neg_iff_add_eq_zero

private def survivors (h d : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  d ∣ p + h ∧ ∀ l ∈ S, ¬ l ∣ p + h

private theorem survivor_density {h : ℕ} (S : Finset ℕ)
    (hS : ∀ l ∈ S, l.Prime ∧ ¬ l ∣ h) (d : ℕ) (hd : 0 < d) (hc : h.Coprime d)
    (hD : ∀ l ∈ S, ¬ l ∣ d) :
    HasPrimeDensity (survivors h d S)
      ((1 / d.totient : ℝ) * ∏ l ∈ S, (1 - 1 / (l - 1 : ℕ) : ℝ)) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, mul_one]
    exact density_congr (divisible_shift_density hd hc) (fun p _ ↦ by simp [survivors])
  | @insert l S hl ih =>
    have hpr := (hS l (mem_insert_self ..)).1
    have hnd := hD l (mem_insert_self ..)
    have hnh := (hS l (mem_insert_self ..)).2
    have hcop := hpr.coprime_iff_not_dvd.mpr hnd
    have hS' := fun t ht ↦ hS t (mem_insert_of_mem ht)
    have hD' := fun t ht ↦ hD t (mem_insert_of_mem ht)
    have hDl (t : ℕ) (ht : t ∈ S) : ¬ t ∣ d * l := by
      have htpr := (hS' t ht).1
      rintro hh
      rcases htpr.dvd_mul.mp hh with h₁ | h₂
      · exact hD' t ht h₁
      · have he := (Nat.prime_dvd_prime_iff_eq htpr hpr).mp h₂
        exact hl (he ▸ ht)
    have h₀ := ih hS' d hd hc hD'
    have h₁ := ih hS' (d * l) (Nat.mul_pos hd hpr.pos)
      (Nat.coprime_mul_iff_right.mpr ⟨hc, (hpr.coprime_iff_not_dvd.mpr hnh).symm⟩) hDl
    have ha : HasPrimeDensity (fun p ↦ survivors h d S p ∧ l ∣ p + h) _ :=
      density_congr h₁ fun p _ ↦ by
        simp only [survivors]
        constructor
        · rintro ⟨hh, hhS⟩
          exact ⟨⟨(dvd_mul_right d l).trans hh, hhS⟩, (dvd_mul_left l d).trans hh⟩
        · rintro ⟨⟨hh, hhS⟩, hhl⟩
          exact ⟨hcop.symm.mul_dvd_of_dvd_of_dvd hh hhl, hhS⟩
    have he := density_congr (density_diff h₀ ha) (Q := survivors h d (insert l S))
      (fun p _ ↦ by simp [survivors]; tauto)
    rw [prod_insert hl, Nat.totient_mul hcop.symm, Nat.totient_prime hpr, Nat.cast_mul] at *
    convert he using 1
    ring

/-- The finite survival product can be made arbitrarily small using auxiliary primes
beyond the shift. The estimate uses Euler's divergent sum of prime reciprocals. -/
private theorem exists_small_sieve (h : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ h < l ∧ 2 < l) ∧
      (∏ l ∈ S, (1 - 1 / (l - 1 : ℕ) : ℝ)) < ε := by
  classical
  let f : ℕ → ℝ := Set.indicator {p | Nat.Prime p} (fun n : ℕ ↦ (1 : ℝ) / n)
  have hf (n : ℕ) : 0 ≤ f n := by
    by_cases hn : n.Prime <;> simp [f, hn]
  let T := max h 2 + 1
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, 1 / ε + ∑ p ∈ range T, f p < ∑ p ∈ V, f p := by
    by_contra! hn
    exact not_summable_one_div_on_primes (summable_of_sum_le hf hn)
  let S := V.filter fun p ↦ p.Prime ∧ T ≤ p
  have hprops (l) (hl : l ∈ S) : l.Prime ∧ h < l ∧ 2 < l := by
    have h₁ := (mem_filter.mp hl).2
    dsimp [T] at h₁
    exact ⟨h₁.1, by omega, by omega⟩
  have hsum : 1 / ε < ∑ l ∈ S, (1 : ℝ) / l := by
    have hpart := sum_filter_add_sum_filter_not V (fun p ↦ p.Prime ∧ T ≤ p) f
    have h₁ : ∑ p ∈ S, f p = ∑ p ∈ S, (1 : ℝ) / p := sum_congr rfl
      (fun p hp ↦ by simp [f, (hprops p hp).1])
    have h₂ : ∑ p ∈ V.filter (fun p ↦ ¬ (p.Prime ∧ T ≤ p)), f p ≤ ∑ p ∈ range T, f p := by
      let A := V.filter (fun p ↦ ¬ (p.Prime ∧ T ≤ p))
      have hcut : ∑ p ∈ A, f p = ∑ p ∈ A.filter (· < T), f p := by
        conv_rhs => rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases ht : p < T
        · simp [ht]
        · have hh := (mem_filter.mp hp).2
          have hnp : ¬ p.Prime := fun hpr ↦ hh ⟨hpr, by omega⟩
          simp [ht, f, hnp]
      rw [show V.filter (fun p ↦ ¬ (p.Prime ∧ T ≤ p)) = A by rfl, hcut]
      exact sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2) (fun i _ _ ↦ hf i)
    change (∑ p ∈ S, f p) + _ = _ at hpart
    linarith
  have hprod (A : Finset ℕ) (hA : A ⊆ S) :
      (∏ p ∈ A, (1 - 1 / (p - 1 : ℕ) : ℝ)) * (1 + ∑ p ∈ A, (1 : ℝ) / p) ≤ 1 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
      have hpr := hprops p (hA (mem_insert_self ..))
      have hp₂ : (2 : ℝ) < p := by exact_mod_cast hpr.2.2
      have hA' : A ⊆ S := fun q hq ↦ hA (mem_insert_of_mem hq)
      have hP : 0 ≤ ∏ q ∈ A, (1 - 1 / (q - 1 : ℕ) : ℝ) := by
        apply prod_nonneg
        intro q hq
        have hq₂ := (hprops q (hA' hq)).2.2
        have hqr : (1 : ℝ) ≤ (q - 1 : ℕ) := by exact_mod_cast (show 1 ≤ q - 1 by omega)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hqr)
      have hQ : 0 ≤ ∑ q ∈ A, (1 : ℝ) / q := by positivity
      have hloc : (1 - 1 / (p - 1 : ℕ) : ℝ) * (1 + 1 / p) ≤ 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have h₁ : 1 / (p : ℝ) ≤ 1 / (p - 1 : ℝ) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        calc
          _ ≤ (1 - 1 / (p : ℝ)) * (1 + 1 / p) := by gcongr
          _ ≤ 1 := by nlinarith [sq_nonneg (1 / (p : ℝ))]
      have hpos : 0 ≤ (1 - 1 / (p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      rw [prod_insert hp, sum_insert hp]
      calc
        _ ≤ (1 - 1 / (p - 1 : ℕ) : ℝ) * (1 + 1 / p) *
              ((∏ q ∈ A, (1 - 1 / (q - 1 : ℕ) : ℝ)) * (1 + ∑ q ∈ A, (1 : ℝ) / q)) := by
            nlinarith [mul_nonneg (mul_nonneg hpos hP) (mul_nonneg (by positivity : 0 ≤ (1 : ℝ) / p) hQ)]
        _ ≤ 1 * 1 := mul_le_mul hloc (ih hA') (mul_nonneg hP (by linarith)) zero_le_one
        _ = _ := by norm_num
  refine ⟨S, hprops, ?_⟩
  have h := hprod S (by rfl)
  have he' := (div_lt_iff₀ he).mp hsum
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ∑ p ∈ S, (1 : ℝ) / p by positivity)]

private theorem scaled_count_le {P Q : ℕ → Prop} (E : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ E → P p → Q p) {X : ℕ} (hX : 1 ≤ X) :
    (primeCount P X : ℝ) * log X / X ≤
      (primeCount Q X : ℝ) * log X / X + E.card * (log X / X) := by
  have hc : (primeCount P X : ℝ) ≤ primeCount Q X + E.card := by
    exact_mod_cast primeCount_le_add E h X
  have hr : 0 ≤ log X / X := div_nonneg (log_nonneg (by exact_mod_cast hX)) X.cast_nonneg
  simpa [mul_div_assoc, add_mul] using mul_le_mul_of_nonneg_right hc hr

/-- Each fixed nonzero prime difference occurs with relative density zero among starts. -/
theorem pairDensityZero_proof : pairDensityZero := by
  intro h hh
  apply tendsto_order.2
  constructor
  · intro ε hε
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact hε.trans_le (by apply div_nonneg _ X.cast_nonneg; apply mul_nonneg (by positivity)
                          exact log_nonneg (by exact_mod_cast hX))
  · intro ε hε
    obtain ⟨S, hS, hsmall⟩ := exists_small_sieve h hε
    have hd := survivor_density S (fun l hl ↦ ⟨(hS l hl).1,
      fun hh' ↦ ((hS l hl).2.1.not_ge (Nat.le_of_dvd hh hh'))⟩) 1 (by decide)
      (Nat.coprime_one_right h) (fun l hl hd ↦ (hS l hl).1.not_dvd_one hd)
    let E := range (S.sup id + 1)
    have he : Tendsto (fun X : ℕ ↦ (E.card : ℝ) * (log X / X)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (E.card : ℝ)
    have ht := hd.add he
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul, add_zero] at ht
    filter_upwards [eventually_ge_atTop 1, ht (gt_mem_nhds hsmall)] with X hX hlim
    refine (scaled_count_le E (Q := survivors h 1 S) ?_ hX).trans_lt hlim
    intro p _ hp hprime
    refine ⟨one_dvd _, fun l hl hlp ↦ ?_⟩
    have heq := (Nat.prime_dvd_prime_iff_eq (hS l hl).1 hprime).mp hlp
    have hle : l ≤ S.sup id := Finset.le_sup (f := id) hl
    exact hp (mem_range.mpr (by omega))

/-- A finite union of prime predicates is bounded by the sum of their counts. -/
theorem primeCount_exists_le {ι : Type*} (J : Finset ι) (Q : ι → ℕ → Prop)
    (X : ℕ) : primeCount (fun p ↦ ∃ j ∈ J, Q j p) X ≤ ∑ j ∈ J, primeCount (Q j) X := by
  classical
  unfold primeCount
  refine (card_le_card (t := J.biUnion fun j ↦ (range X).filter (fun p ↦ p.Prime ∧ Q j p)) ?_).trans
    (card_biUnion_le ..)
  intro p hp
  obtain ⟨hpX, hppr, j, hj, hpj⟩ := (by simpa [and_assoc] using hp :
    p < X ∧ p.Prime ∧ ∃ j ∈ J, Q j p)
  exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_range.mpr hpX, hppr, hpj⟩⟩

/-- Fixed bounded gap tails have density zero already after division by X/log X. -/
theorem hasPrimeDensity_boundedStarts (B : ℝ) : HasPrimeDensity (boundedStarts B) 0 := by
  classical
  let J := Icc 1 ⌊2 * B⌋₊
  have cover (p) (_ : p.Prime) (hp : boundedStarts B p) : ∃ j ∈ J, (p + j).Prime := by
    obtain ⟨n, rfl, hn⟩ := hp
    let p₀ := Nat.nth Nat.Prime n
    let p₁ := Nat.nth Nat.Prime (n + 1)
    have hlt : p₀ < p₁ := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
    have hspan := GapWheelTargets.spanBound_proof n 1 B hn
    have hnle : p₁ - p₀ ≤ ⌊2 * B⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hlt.le]
      simpa [p₀, p₁] using hspan
    refine ⟨p₁ - p₀, mem_Icc.mpr ⟨by omega, hnle⟩, ?_⟩
    rw [show p₀ + (p₁ - p₀) = p₁ by omega]
    exact Nat.prime_nth_prime _
  have hsum := tendsto_finsetSum J (fun j hj ↦ pairDensityZero_proof j (mem_Icc.mp hj).1)
  simp only [sum_const_zero] at hsum
  apply squeeze_zero' _ _ hsum
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact div_nonneg (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hX))) X.cast_nonneg
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hct := (primeCount_le_add (P := boundedStarts B) ∅ (fun p hp _ ↦ cover p hp) X)
    simp only [card_empty, add_zero] at hct
    have hcu := hct.trans (primeCount_exists_le J (fun j p ↦ (p + j).Prime) X)
    have he : (primeCount (boundedStarts B) X : ℝ) ≤ ∑ j ∈ J, (primeCount (fun p ↦ (p + j).Prime) X : ℝ) := by
      exact_mod_cast hcu
    have hr : 0 ≤ log X / X := div_nonneg (log_nonneg (by exact_mod_cast hX)) X.cast_nonneg
    simpa [mul_div_assoc, sum_mul] using mul_le_mul_of_nonneg_right he hr

/-- The proportion of all prime starts with bounded weighted gap tail tends to zero. -/
theorem boundedGapDensityZero_proof : boundedGapDensityZero := by
  intro B
  have hall : HasPrimeDensity (fun _ ↦ True) 1 :=
    density_congr (by simpa using (hasPrimeDensity_mod (q := 1) (a := 0) (by decide) (by decide) (by decide)))
      (fun p _ ↦ by simp [Nat.mod_one])
  simpa using (hasPrimeDensity_boundedStarts B).tendsto_div hall one_ne_zero

/-- The equivalent empirical proportion over the first N zero-based prime indices. -/
theorem tendsto_boundedGap_indexDensity (B : ℝ) :
    Tendsto (fun N : ℕ ↦ (#{n ∈ range N | gapTail n ≤ B} : ℝ) / N) atTop (𝓝 0) := by
  classical
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h := (boundedGapDensityZero_proof B).comp inc.tendsto_atTop
  apply h.congr
  intro N
  have hc : primeCount (boundedStarts B) (Nat.nth Nat.Prime N) = #{n ∈ range N | gapTail n ≤ B} := by
    let P := (range (Nat.nth Nat.Prime N)).filter (fun p ↦ p.Prime ∧ boundedStarts B p)
    let J := (range N).filter (fun n ↦ gapTail n ≤ B)
    have he : P = J.image (Nat.nth Nat.Prime) := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨hpX, _, hbs⟩ := mem_filter.mp hp
        obtain ⟨n, rfl, hn⟩ := hbs
        exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (inc.lt_iff_lt.mp (mem_range.mp hpX)), hn⟩, rfl⟩
      · intro hp
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
        obtain ⟨hnN, hh⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (inc (mem_range.mp hnN)), Nat.prime_nth_prime n, n, rfl, hh⟩
    change P.card = J.card
    rw [he, card_image_of_injective _ inc.injective]
  have hd : primeCount (fun _ ↦ True) (Nat.nth Nat.Prime N) = N := by
    simp only [primeCount, and_true, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  simp [hc, hd]

end RokickiConstant.PrimeGapDensity
#print axioms RokickiConstant.PrimeGapDensity.boundedGapDensityZero_proof
