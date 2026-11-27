/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstantPNT.LeastNonresiduePrediction

/-!
# Predicting the least nonresidue from an arbitrary modulus

Among the eligible primes `P` (odd primes for which `2` is a square), observe only the class of
`P` modulo a fixed positive integer `m` and predict whether the least nonresidue `ℓ(P)` is `3`
modulo `4`. Write `r₁ = 3, r₂ = 5, …` for the odd primes. If `4 ∤ m` put `K = 0`. Otherwise let
`r_(K+1)` be the first odd prime not dividing `m` (`IsFirstMissing`). The sharp limiting error of
every rule on `P mod m` is `e_K = 2⁻ᴷ min({2ᴷρ}, 1 - {2ᴷρ})` (`optimalError K`).

**Attaining rule.** By quadratic reciprocity, `P mod m` determines the signs of `r₁, …, r_K` on
the primes `P ∤ m`, when `4 ∣ m`. The rule `firstMissingRule K` answers whether the first
nonsquare among them, or else `r_(K+1)`, is `3` modulo `4`. On the eligible primes not dividing
`m` it answers whether `min(ℓ(P), r_(K+1)) ≡ 3 (mod 4)` (`firstMissingRule_mod_iff`), exactly as
the optimal rule modulo `8 r₁ ⋯ r_K` does. Its limiting error is therefore `e_K`
(`tendsto_modulusDisagreement_firstMissingRule`).

**Lower bound.** Inside every reduced class modulo `m`, the eligible primes at which `r_(K+1)` is a
nonsquare make up exactly half of the eligible primes of the class
(`exists_hasPrimeDensity_half`). For `4 ∣ m` this follows from the one-sign law
`hasPrimeDensity_signs` on each eligible class modulo `8m`, since `r_(K+1) ∤ 8m`. For `4 ∤ m`, so
that `K = 0` and `r₁ = 3`, refine to classes modulo `24m`. Adding a suitable multiple of `m` swaps
the residues `1` and `7` modulo `8` and fixes the classes modulo `m` and modulo `3`. By
reciprocity it reverses the sign of `3`. On those primes `ℓ(P) ≤ r_(K+1)`, so the attaining rule
is correct there, whatever signs later prime factors of `m` reveal. Changing the prediction on a
class therefore adds at least the count of these primes and removes at most the count of the
remaining eligible primes of the class. These two counts have equal densities. Summing over the
finitely many classes where a rule differs from `firstMissingRule K` gives
`eventually_lt_modulusDisagreement`, without assuming that the rule's error converges.

**Existence of the limit.** For any rule, replacing the target by the optimal rule modulo
`8 r₁ ⋯ r_L` gives a periodic disagreement, which has a density by the prime number theorem in
progressions (`hasPrimeDensity_mod_mem`). The two disagreement fractions differ by at most the
error of the replacement, which tends to `e_L ≤ 2⁻ᴸ`. Hence the disagreement fractions form a
Cauchy sequence (`exists_tendsto_modulusDisagreement`).

## Main definitions

* `RokickiConstant.PNT.modulusDisagreement m G X`: the fraction of eligible primes below `X` at
  which the rule `G` applied to `P mod m` is wrong.
* `RokickiConstant.PNT.IsFirstMissing m N`: `m` reveals the signs of exactly the first `N` odd
  primes before its first missing sign.
* `RokickiConstant.PNT.firstMissingRule N c`: the attaining rule on the class `c`.

## Main statements

* `RokickiConstant.PNT.existsUnique_isFirstMissing`: the length `N` exists and is unique.
* `RokickiConstant.PNT.tendsto_modulusDisagreement_firstMissingRule`: the explicit rule attains
  `optimalError N`.
* `RokickiConstant.PNT.eventually_lt_modulusDisagreement`: no rule on `P mod m` does better.
* `RokickiConstant.PNT.classification_modulusDisagreement`: the combined classification.
* `RokickiConstant.PNT.exists_tendsto_modulusDisagreement`: every rule has a limiting error.

## Tags

least quadratic nonresidue, quadratic reciprocity, residue class, natural density
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset Real

namespace RokickiConstant.PNT

/-- The fraction of eligible primes below `X` at which the rule `G`, applied to the class of the
prime modulo `m`, disagrees with whether its least nonresidue is `3` modulo `4`. -/
noncomputable def modulusDisagreement (m : ℕ) (G : ℕ → Prop) (X : ℕ) : ℝ :=
  (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
    (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
    primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X

/-- The modulus `m` reveals the signs of exactly the first `N` odd primes before its first missing
sign. When `4` does not divide `m`, already the first sign is undetermined. -/
def IsFirstMissing (m N : ℕ) : Prop :=
  (¬4 ∣ m ∧ N = 0) ∨ (4 ∣ m ∧ (∀ k < N, oddPrime k ∣ m) ∧ ¬oddPrime N ∣ m)

/-- The rule attaining the minimum error from the class `c` modulo `m`. If one of the first `N`
odd primes is predicted by reciprocity to be a nonsquare, answer whether the first such prime is
`3` modulo `4`. Otherwise answer whether `r_(N+1)` is. -/
def firstMissingRule (N c : ℕ) : Prop :=
  (∃ k < N, ¬classSign c (k + 1) ∧ (∀ j < k, classSign c (j + 1)) ∧ oddPrime k % 4 = 3) ∨
    ((∀ k < N, classSign c (k + 1)) ∧ oddPrime N % 4 = 3)

/-- The modulus is divisible by every odd prime before the first missing one. -/
theorem IsFirstMissing.forall_dvd {m N : ℕ} (hN : IsFirstMissing m N) :
    ∀ k < N, oddPrime k ∣ m := by
  rcases hN with ⟨-, rfl⟩ | ⟨-, h, -⟩
  · exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  · exact h

/-- A positive first missing length forces `4 ∣ m`. -/
theorem IsFirstMissing.four_dvd {m N : ℕ} (hN : IsFirstMissing m N) : 0 < N → 4 ∣ m := by
  rcases hN with ⟨-, rfl⟩ | ⟨h, -⟩
  · exact fun h ↦ absurd h (lt_irrefl 0)
  · exact fun _ ↦ h

section Counting

/-- Splitting a count of primes along a second predicate. -/
theorem primeCount_and_add_primeCount_and_not (P R : ℕ → Prop) (X : ℕ) :
    primeCount (fun p ↦ P p ∧ R p) X + primeCount (fun p ↦ P p ∧ ¬R p) X = primeCount P X := by
  classical
  unfold primeCount
  rw [← card_filter_add_card_filter_not (s := {p ∈ range X | p.Prime ∧ P p}) R, filter_filter,
    filter_filter]
  congr 2 <;> ext p <;> simp only [mem_filter] <;> tauto

/-- A count of primes is at most the sum of two counts covering it. -/
theorem primeCount_le_primeCount_add_primeCount {P Q R : ℕ → Prop}
    (h : ∀ p, p.Prime → P p → Q p ∨ R p) (X : ℕ) :
    primeCount P X ≤ primeCount Q X + primeCount R X := by
  classical
  unfold primeCount
  refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at hp ⊢
  rcases h p hp.2.1 hp.2.2 with h' | h'
  · exact Or.inl ⟨hp.1, hp.2.1, h'⟩
  · exact Or.inr ⟨hp.1, hp.2.1, h'⟩

/-- Removing the primes satisfying a predicate with a density from a population with a density. -/
theorem HasPrimeDensity.and_not {P R : ℕ → Prop} {a b : ℝ} (hP : HasPrimeDensity P a)
    (hR : HasPrimeDensity (fun p ↦ P p ∧ R p) b) :
    HasPrimeDensity (fun p ↦ P p ∧ ¬R p) (a - b) := by
  refine (hP.sub hR).congr fun X ↦ ?_
  rw [← primeCount_and_add_primeCount_and_not P R X]
  push_cast
  ring

/-- A constant divided by the number of eligible primes tends to `0`. -/
theorem tendsto_const_div_primeCount_eligible (C : ℝ) :
    Tendsto (fun X ↦ C / primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun X : ℕ ↦ C * (log X / X)) atTop (𝓝 0) := by
    have h : Tendsto (fun X : ℕ ↦ log X / X) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul C
  have h₂ := h₁.div hasPrimeDensity_eligible (by norm_num)
  rw [zero_div] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hl : log X / X ≠ 0 := div_ne_zero (log_pos hX').ne' (by positivity)
  simp only [Pi.div_apply]
  rw [mul_div_assoc (primeCount _ X : ℝ)]
  exact mul_div_mul_right C _ hl

/-- For a prime, being eligible means lying in the class `1` or `7` modulo `8`. -/
theorem eligible_iff_mod_eight {p : ℕ} (hp : p.Prime) :
    (2 < p ∧ 2 < leastNonresidue p) ↔ (p % 8 = 1 ∨ p % 8 = 7) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_le_leastNonresidue hp2
  have hl := leastNonresidue_eq_nth_iff hp2 0
  rw [Nat.nth_prime_zero_eq_two, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp2] at hl
  have := hp.two_le
  simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, true_and] at hl
  constructor
  · rintro ⟨-, h'⟩
    by_contra hn
    exact h'.ne' (hl.mpr hn)
  · intro h'
    refine ⟨by omega, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (hl.mp h2.symm) (not_not.mpr h')

/-- A residue is coprime to the modulus exactly when the number is. -/
theorem coprime_mod_iff {d n : ℕ} : (d % n).Coprime n ↔ d.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- A prime larger than the modulus lies in a reduced class. -/
theorem coprime_mod_of_lt {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hlt : n < p) :
    (p % n).Coprime n := by
  have hpn : ¬p ∣ n := fun h ↦ absurd (Nat.le_of_dvd hn h) (by omega)
  exact coprime_mod_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)

/-- **Periodic predicates have densities.** The primes whose class modulo `n` satisfies `R` have
density equal to the proportion of the reduced classes satisfying `R`. -/
theorem hasPrimeDensity_mod_mem {n : ℕ} (hn : 0 < n) (R : ℕ → Prop) [DecidablePred R] :
    HasPrimeDensity (fun p ↦ R (p % n)) (#{d ∈ range n | d.Coprime n ∧ R d} / n.totient) := by
  set J := {d ∈ range n | d.Coprime n ∧ R d}
  have h := HasPrimeDensity.sum (P := fun p ↦ ∃ d ∈ J, p % n = d) J
    (fun d hd ↦ hasPrimeDensity_mod hn (mem_filter.mp hd).2.1 (mem_range.mp (mem_filter.mp hd).1))
    (fun p _ j _ k _ hj hk ↦ hj.symm.trans hk) (fun p _ ↦ Iff.rfl)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div] at h
  refine h.congr_finite (range (n + 1)) fun p hp hpn ↦ ?_
  have hlt : n < p := by simpa using hpn
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (mem_filter.mp hd).2.2
  · intro hR
    exact ⟨_, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn), coprime_mod_of_lt hp hn hlt, hR⟩,
      rfl⟩

end Counting

section Rule

/-- On the eligible primes not dividing `m`, the rule `firstMissingRule N` answers whether
`min(ℓ(P), r_(N+1))` is `3` modulo `4`, provided `m` is divisible by `r₁, …, r_N` and, when
`N > 0`, by `4`. -/
theorem firstMissingRule_mod_iff {m N p : ℕ} (hK : ∀ k < N, oddPrime k ∣ m)
    (h4 : 0 < N → 4 ∣ m) (hp : p.Prime) (hpm : ¬p ∣ m) (he : 2 < p ∧ 2 < leastNonresidue p) :
    firstMissingRule N (p % m) ↔ min (leastNonresidue p) (oddPrime N) % 4 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hcs (k : ℕ) (hk : k < N) :
      classSign (p % m) (k + 1) ↔ IsSquare ((oddPrime k : ℕ) : ZMod p) := by
    have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
    have hpr : p ≠ oddPrime k := fun h ↦ hpm (h ▸ hK k hk)
    rw [classSign, isSquare_iff_of_mod_eq (h4 (by omega)) (prime_oddPrime k) (by omega) (hK k hk)
      hp hp2 hpr rfl]
  obtain ⟨j, hj⟩ : ∃ j, leastNonresidueIndex p = j + 1 := by
    have h0 : leastNonresidueIndex p ≠ 0 := by
      intro h0
      have h := ((leastNonresidueIndex_eq_iff hp2 0).mp h0).2
      rw [Nat.nth_prime_zero_eq_two] at h
      exact h (isSquare_of_lt_leastNonresidue two_pos he.2)
    exact ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
  have hl : leastNonresidue p = oddPrime j := by
    rw [← nth_leastNonresidueIndex hp2, hj]
    rfl
  have hspec := (leastNonresidueIndex_eq_iff hp2 (j + 1)).mp hj
  have hsq (i : ℕ) (hi : i < j) : IsSquare ((oddPrime i : ℕ) : ZMod p) := hspec.1 (i + 1) (by omega)
  have hns : ¬IsSquare ((oddPrime j : ℕ) : ZMod p) := hspec.2
  rw [hl, firstMissingRule]
  rcases lt_or_ge j N with hjN | hjN
  · rw [min_eq_left (oddPrime_strictMono hjN).le]
    constructor
    · rintro (⟨k, hk, h₁, h₂, h₃⟩ | ⟨h₁, -⟩)
      · rcases lt_trichotomy k j with h | rfl | h
        · exact absurd ((hcs k hk).mpr (hsq k h)) h₁
        · exact h₃
        · exact absurd ((hcs j hjN).mp (h₂ j h)) hns
      · exact absurd ((hcs j hjN).mp (h₁ j hjN)) hns
    · intro h₃
      exact Or.inl ⟨j, hjN, fun h ↦ hns ((hcs j hjN).mp h),
        fun i hi ↦ (hcs i (by omega)).mpr (hsq i hi), h₃⟩
  · rw [min_eq_right (oddPrime_strictMono.monotone hjN)]
    have hall (k : ℕ) (hk : k < N) : classSign (p % m) (k + 1) :=
      (hcs k hk).mpr (hsq k (by omega))
    constructor
    · rintro (⟨k, hk, h₁, -, -⟩ | ⟨-, h₃⟩)
      · exact absurd (hall k hk) h₁
      · exact h₃
    · exact fun h₃ ↦ Or.inr ⟨hall, h₃⟩

/-- Where `r_(N+1)` is a nonsquare, the attaining rule predicts the least nonresidue correctly. -/
theorem firstMissingRule_mod_iff_of_not_isSquare {m N p : ℕ} (hK : ∀ k < N, oddPrime k ∣ m)
    (h4 : 0 < N → 4 ∣ m) (hp : p.Prime) (hpm : ¬p ∣ m) (he : 2 < p ∧ 2 < leastNonresidue p)
    (hns : ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) :
    firstMissingRule N (p % m) ↔ leastNonresidue p % 4 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [firstMissingRule_mod_iff hK h4 hp hpm he,
    min_eq_left (leastNonresidue_le (oddPrime_pos N) hns)]

/-- **The explicit rule attains the minimum.** If `m` is divisible by `r₁, …, r_N`, and by `4`
when `N > 0`, then the error of `firstMissingRule N` on `P mod m` tends to `optimalError N`. -/
theorem tendsto_modulusDisagreement_firstMissingRule {m N : ℕ} (hm : 0 < m)
    (hK : ∀ k < N, oddPrime k ∣ m) (h4 : 0 < N → 4 ∣ m) :
    Tendsto (modulusDisagreement m (firstMissingRule N)) atTop (𝓝 (optimalError N)) := by
  have h := hasPrimeDensity_eligible.of_tendsto_div (by norm_num)
    (tendsto_disagreement_optimalRule N)
  have h' := h.congr_finite (Q := fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3))
    (range (m + 1) ∪ predictionExceptions N) fun p hp hpE ↦ by
    simp only [mem_union, not_or, mem_range, not_lt] at hpE
    have hpm : ¬p ∣ m := fun h ↦ absurd (Nat.le_of_dvd hm h) (by omega)
    have hpQ := not_dvd_predictionModulus hp hpE.2
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨h₁, h₂, ?_⟩
      rwa [firstMissingRule_mod_iff hK h4 hp hpm ⟨h₁, h₂⟩, ← optimalRule_mod_iff hp hpQ]
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨h₁, h₂, ?_⟩
      rwa [optimalRule_mod_iff hp hpQ, ← firstMissingRule_mod_iff hK h4 hp hpm ⟨h₁, h₂⟩]
  have ht := h'.tendsto_div hasPrimeDensity_eligible (by norm_num)
  rwa [mul_div_cancel_right₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at ht

end Rule

section Half

/-- For `4 ∣ m` and `r_(N+1) ∤ m`, inside each reduced class modulo `m` exactly half of the
eligible primes have `r_(N+1)` as a nonsquare, by the one-sign law modulo `8m`. -/
theorem exists_hasPrimeDensity_half_of_four_dvd {m N c : ℕ} (hm : 0 < m) (hm4 : 4 ∣ m)
    (hr : ¬oddPrime N ∣ m) :
    ∃ α : ℝ, HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7)) α ∧
      HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
        ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) (α / 2) := by
  classical
  set n := 8 * m
  have hn : 0 < n := by omega
  have hmn : m ∣ n := dvd_mul_left m 8
  have h8n : 8 ∣ n := dvd_mul_right 8 m
  set R : ℕ → Prop := fun d ↦ d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)
  set J := {d ∈ range n | d.Coprime n ∧ R d}
  refine ⟨#J / n.totient, ?_, ?_⟩
  · refine (hasPrimeDensity_mod_mem hn R).congr_finite ∅ fun p _ _ ↦ ?_
    simp only [R, Nat.mod_mod_of_dvd _ hmn, Nat.mod_mod_of_dvd _ h8n]
  have hrn : ∀ s ∈ ({oddPrime N} : Finset ℕ), s.Prime ∧ s ≠ 2 ∧ ¬s ∣ n := by
    intro s hs
    rw [mem_singleton] at hs
    subst hs
    have h3 : 3 ≤ oddPrime N := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le N)
    refine ⟨prime_oddPrime N, by omega, fun hdvd ↦ ?_⟩
    rcases (Nat.Prime.dvd_mul (prime_oddPrime N)).mp hdvd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (prime_oddPrime N) Nat.prime_two).mp
        ((prime_oddPrime N).dvd_of_dvd_pow (n := 3) (by norm_num; exact h))
      omega
    · exact hr h
  have h := HasPrimeDensity.sum (P := fun p ↦ ∃ d ∈ J, p % n = d ∧
      ∀ s ∈ ({oddPrime N} : Finset ℕ), (IsSquare (s : ZMod p) ↔ False)) J
    (fun d hd ↦ hasPrimeDensity_signs {oddPrime N} (fun _ ↦ False) n d (dvd_trans (by norm_num) h8n)
      (mem_range.mp (mem_filter.mp hd).1) (mem_filter.mp hd).2.1 hrn)
    (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1) (fun p _ ↦ Iff.rfl)
  rw [sum_const, nsmul_eq_mul, card_singleton] at h
  have h' := h.congr_finite (Q := fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
      ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) (range (n + 1)) fun p hp hpE ↦ by
    have hlt : n < p := by simpa using hpE
    simp only [mem_singleton, forall_eq, iff_false]
    constructor
    · rintro ⟨d, hd, rfl, hns⟩
      obtain ⟨h₁, h₂⟩ := (mem_filter.mp hd).2.2
      rw [Nat.mod_mod_of_dvd _ hmn] at h₁
      rw [Nat.mod_mod_of_dvd _ h8n] at h₂
      exact ⟨h₁, h₂, hns⟩
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨p % n, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),
        coprime_mod_of_lt hp hn hlt, ?_⟩, rfl, h₃⟩
      simp only [R, Nat.mod_mod_of_dvd _ hmn, Nat.mod_mod_of_dvd _ h8n]
      exact ⟨h₁, h₂⟩
  convert h' using 1
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  field_simp

/-- A multiple of `m` adding `6` modulo `8` and fixing the class modulo `3`, for `4 ∤ m`. -/
private theorem exists_three_dvd_mul_mod_eight {m : ℕ} (hm4 : ¬4 ∣ m) :
    ∃ t, 3 ∣ t ∧ m * t % 8 = 6 := by
  have h : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h
  · exact ⟨6, by norm_num, by rw [Nat.mul_mod, h]⟩
  · exact ⟨3, by norm_num, by rw [Nat.mul_mod, h]⟩
  · exact ⟨18, by norm_num, by rw [Nat.mul_mod, h]⟩
  · exact ⟨6, by norm_num, by rw [Nat.mul_mod, h]⟩
  · exact ⟨9, by norm_num, by rw [Nat.mul_mod, h]⟩
  · exact ⟨18, by norm_num, by rw [Nat.mul_mod, h]⟩

open scoped Classical in
/-- For `4 ∤ m`, the eligible classes modulo `24m` above a reduced class modulo `m` split evenly
according to the sign of `3`. A shift by a multiple of `m` exchanges the residues `1` and `7`
modulo `8` and fixes the residues modulo `m` and modulo `3`, so it reverses the sign of `3`. -/
private theorem card_filter_classSign_eq {m c : ℕ} (hm : 0 < m) (hm4 : ¬4 ∣ m)
    (hcop : c.Coprime m) :
    #({d ∈ range (8 * (3 * m)) | d.Coprime (8 * (3 * m)) ∧ d % m = c ∧
      (d % 8 = 1 ∨ d % 8 = 7)}.filter fun d ↦ ¬classSign d 1) =
    #({d ∈ range (8 * (3 * m)) | d.Coprime (8 * (3 * m)) ∧ d % m = c ∧
      (d % 8 = 1 ∨ d % 8 = 7)}.filter fun d ↦ classSign d 1) := by
  classical
  set n := 8 * (3 * m)
  set J := {d ∈ range n | d.Coprime n ∧ d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)}
  have hn : 0 < n := by omega
  have h8n : 8 ∣ n := dvd_mul_right 8 _
  have h3n : 3 ∣ n := dvd_mul_of_dvd_right (dvd_mul_right 3 m) 8
  have hmn : m ∣ n := dvd_mul_of_dvd_right (dvd_mul_left m 3) 8
  obtain ⟨t, ⟨s, rfl⟩, ht⟩ := exists_three_dvd_mul_mod_eight hm4
  let ψ : ℕ → ℕ := fun d ↦ if d % 8 = 1 then (d + m * (3 * s)) % n else (d + m * (3 * (3 * s))) % n
  have ht' : m * (3 * (3 * s)) % 8 = 2 := by
    rw [show m * (3 * (3 * s)) = 3 * (m * (3 * s)) by ring, Nat.mul_mod, ht]
  have hψ (d : ℕ) (hd : d % 8 = 1 ∨ d % 8 = 7) : ψ d < n ∧ ψ d % m = d % m ∧
      ψ d % 3 = d % 3 ∧ (ψ d % 8 = 7 ↔ d % 8 = 1) ∧ (ψ d % 8 = 1 ∨ ψ d % 8 = 7) := by
    simp only [ψ]
    split_ifs with h1
    · refine ⟨Nat.mod_lt _ hn, ?_, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ hmn, Nat.add_mul_mod_self_left]
      · rw [Nat.mod_mod_of_dvd _ h3n, show m * (3 * s) = 3 * (m * s) by ring,
          Nat.add_mul_mod_self_left]
      · rw [Nat.mod_mod_of_dvd _ h8n, Nat.add_mod, h1, ht]
        omega
    · refine ⟨Nat.mod_lt _ hn, ?_, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ hmn, Nat.add_mul_mod_self_left]
      · rw [Nat.mod_mod_of_dvd _ h3n, show m * (3 * (3 * s)) = 3 * (m * (3 * s)) by ring,
          Nat.add_mul_mod_self_left]
      · rw [Nat.mod_mod_of_dvd _ h8n, Nat.add_mod, ht']
        omega
  have hcop' (d : ℕ) (h₁ : d % m = c) (h₃ : d % 3 ≠ 0) (h₈ : d % 8 = 1 ∨ d % 8 = 7) :
      d.Coprime n := by
    have hm' : d.Coprime m := coprime_mod_iff.mp (h₁ ▸ hcop)
    have h3' : d.Coprime 3 := coprime_mod_iff.mp (by
      have : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases this with h | h <;> rw [h] <;> decide)
    have h8' : d.Coprime 8 := coprime_mod_iff.mp (by rcases h₈ with h | h <;> rw [h] <;> decide)
    exact Nat.Coprime.mul_right h8' (Nat.Coprime.mul_right h3' hm')
  have h3d (d : ℕ) (hd : d.Coprime n) : d % 3 ≠ 0 := by
    intro h
    have : 3 ∣ Nat.gcd d n := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3n
    rw [hd.gcd_eq_one] at this
    omega
  have hsign (d : ℕ) (hd : d % 8 = 1 ∨ d % 8 = 7) : classSign (ψ d) 1 ↔ ¬classSign d 1 := by
    obtain ⟨-, -, h3, h8, h8'⟩ := hψ d hd
    have hz : ((ψ d : ℕ) : ZMod (oddPrime 0)) = (d : ZMod (oddPrime 0)) := by
      rw [ZMod.natCast_eq_natCast_iff', oddPrime_zero, h3]
    have h3m : oddPrime 0 % 4 = 3 := by rw [oddPrime_zero]
    simp only [classSign, hz, h3m, and_true]
    have : ψ d % 4 = 3 ↔ ¬d % 4 = 3 := by omega
    rw [this]
    tauto
  have hinj : Set.InjOn ψ J := by
    intro a ha b hb hab
    obtain ⟨ha₁, -, -, ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb₁, -, -, hb₂⟩ := mem_filter.mp hb
    have ha8 := (hψ a ha₂).2.2.2.1
    have hb8 := (hψ b hb₂).2.2.2.1
    have hab8 : a % 8 = 1 ↔ b % 8 = 1 := by rw [← ha8, ← hb8, hab]
    have hlt (x : ℕ) (hx : x ∈ range n) : x % n = x := Nat.mod_eq_of_lt (mem_range.mp hx)
    simp only [ψ] at hab
    by_cases h1 : a % 8 = 1
    · simp only [h1, hab8.mp h1, ↓reduceIte] at hab
      have := Nat.ModEq.add_right_cancel' _ hab
      rwa [Nat.ModEq, hlt a ha₁, hlt b hb₁] at this
    · simp only [h1, mt hab8.mpr h1, ↓reduceIte] at hab
      have := Nat.ModEq.add_right_cancel' _ hab
      rwa [Nat.ModEq, hlt a ha₁, hlt b hb₁] at this
  have hmem (d : ℕ) (hd : d ∈ J) : ψ d ∈ J := by
    obtain ⟨-, hd₂, hd₃, hd₄⟩ := mem_filter.mp hd
    obtain ⟨hψ₁, hψ₂, hψ₃, -, hψ₅⟩ := hψ d hd₄
    exact mem_filter.mpr ⟨mem_range.mpr hψ₁,
      hcop' _ (hψ₂.trans hd₃) (hψ₃ ▸ h3d d hd₂) hψ₅, hψ₂.trans hd₃, hψ₅⟩
  have hsub (Q : ℕ → Prop) [DecidablePred Q] : (↑(J.filter Q) : Set ℕ) ⊆ ↑J :=
    coe_subset.mpr (filter_subset _ _)
  refine le_antisymm (card_le_card_of_injOn ψ (fun d hd ↦ ?_) (hinj.mono (hsub _)))
    (card_le_card_of_injOn ψ (fun d hd ↦ ?_) (hinj.mono (hsub _)))
  · rw [mem_coe, mem_filter] at hd ⊢
    exact ⟨hmem d hd.1, (hsign d (mem_filter.mp hd.1).2.2.2).mpr hd.2⟩
  · rw [mem_coe, mem_filter] at hd ⊢
    exact ⟨hmem d hd.1, fun h ↦ (hsign d (mem_filter.mp hd.1).2.2.2).mp h hd.2⟩

/-- For `4 ∤ m`, inside each reduced class modulo `m` exactly half of the eligible primes have `3`
as a nonsquare. -/
theorem exists_hasPrimeDensity_half_of_not_four_dvd {m c : ℕ} (hm : 0 < m) (hm4 : ¬4 ∣ m)
    (hcop : c.Coprime m) :
    ∃ α : ℝ, HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7)) α ∧
      HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
        ¬IsSquare ((oddPrime 0 : ℕ) : ZMod p)) (α / 2) := by
  classical
  have hcard := card_filter_classSign_eq hm hm4 hcop
  set n := 8 * (3 * m) with hn_def
  have hn : 0 < n := by omega
  have h8n : 8 ∣ n := dvd_mul_right 8 _
  have h3n : 3 ∣ n := dvd_mul_of_dvd_right (dvd_mul_right 3 m) 8
  have hmn : m ∣ n := dvd_mul_of_dvd_right (dvd_mul_left m 3) 8
  set J := {d ∈ range n | d.Coprime n ∧ d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)} with hJ
  have hsplit := card_filter_add_card_filter_not (s := J) (fun d ↦ classSign d 1)
  refine ⟨#J / n.totient, ?_, ?_⟩
  · refine (hasPrimeDensity_mod_mem hn fun d ↦ d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)).congr_finite ∅
      fun p _ _ ↦ ?_
    simp only [Nat.mod_mod_of_dvd _ hmn, Nat.mod_mod_of_dvd _ h8n]
  have h := hasPrimeDensity_mod_mem hn fun d ↦ (d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)) ∧
    ¬classSign d 1
  have hJ' : #{d ∈ range n | d.Coprime n ∧ ((d % m = c ∧ (d % 8 = 1 ∨ d % 8 = 7)) ∧
      ¬classSign d 1)} = #(J.filter fun d ↦ ¬classSign d 1) := by
    rw [hJ, filter_filter]
    congr 1
    ext d
    simp only [mem_filter]
    tauto
  rw [hJ'] at h
  have h' := h.congr_finite (Q := fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
      ¬IsSquare ((oddPrime 0 : ℕ) : ZMod p)) (range (n + 1)) fun p hp hpE ↦ by
    have hlt : n < p := by simpa using hpE
    have h3 : oddPrime 0 = 3 := oddPrime_zero
    have hs : IsSquare ((oddPrime 0 : ℕ) : ZMod p) ↔ classSign (p % n) 1 :=
      isSquare_iff_of_mod_eq (dvd_trans (by norm_num) h8n) (prime_oddPrime 0) (by omega)
        (h3 ▸ h3n) hp (by omega) (by omega) rfl
    rw [hs, Nat.mod_mod_of_dvd _ hmn, Nat.mod_mod_of_dvd _ h8n, and_assoc]
  convert h' using 1
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hc : (#J : ℝ) = 2 * #(J.filter fun d ↦ ¬classSign d 1) := by
    have : #J = 2 * #(J.filter fun d ↦ ¬classSign d 1) := by omega
    exact_mod_cast this
  rw [hc]
  field_simp

/-- **Half of each class is fair.** Let `m` be positive and let `r_(N+1)` be its first missing odd
prime. Inside every reduced class modulo `m`, the eligible primes at which `r_(N+1)` is a
nonsquare have exactly half the density of all eligible primes of the class. -/
theorem exists_hasPrimeDensity_half {m N : ℕ} (hm : 0 < m) (hN : IsFirstMissing m N) (c : ℕ)
    (hcop : c.Coprime m) :
    ∃ α : ℝ, HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7)) α ∧
      HasPrimeDensity (fun p ↦ p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
        ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) (α / 2) := by
  rcases hN with ⟨h4, rfl⟩ | ⟨h4, -, hr⟩
  · exact exists_hasPrimeDensity_half_of_not_four_dvd hm h4 hcop
  · exact exists_hasPrimeDensity_half_of_four_dvd hm h4 hr

end Half

section LowerBound

/-- **No rule on `P mod m` beats the first missing prime.** For `N` as in `IsFirstMissing`, every
rule `G` applied to the class of `P` modulo `m` eventually misclassifies more than any
`b < optimalError N` of the eligible primes. No limit is assumed to exist. -/
theorem eventually_lt_modulusDisagreement {m N : ℕ} (hm : 0 < m) (hN : IsFirstMissing m N)
    (G : ℕ → Prop) {b : ℝ} (hb : b < optimalError N) :
    ∀ᶠ X in atTop, b < modulusDisagreement m G X := by
  classical
  have hK := hN.forall_dvd
  have h4 := hN.four_dvd
  choose! α hα using exists_hasPrimeDensity_half hm hN
  set E : Finset ℕ := range (m + 1) with hE
  set J := {c ∈ range m | c.Coprime m ∧ ¬(G c ↔ firstMissingRule N c)}
  have hout {p : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
      ¬p ∣ m ∧ (p % m).Coprime m ∧ p % m < m := by
    have hlt : m < p := by simpa [hE] using hpE
    exact ⟨fun h ↦ absurd (Nat.le_of_dvd hm h) (by omega), coprime_mod_of_lt hp hm hlt,
      Nat.mod_lt _ hm⟩
  -- The eligible primes on which `G` departs from the attaining rule.
  have hQ : HasPrimeDensity (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
      ¬(G (p % m) ↔ firstMissingRule N (p % m))) (∑ c ∈ J, α c) := by
    refine (HasPrimeDensity.sum (P := fun p ↦ ∃ c ∈ J, p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7)) J
      (fun c hc ↦ (hα c (mem_filter.mp hc).2.1).1)
      (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1) (fun p _ ↦ Iff.rfl)).congr_finite E
      fun p hp hpE ↦ ?_
    obtain ⟨-, hcop, hlt⟩ := hout hp hpE
    rw [eligible_iff_mod_eight hp]
    constructor
    · rintro ⟨c, hc, rfl, h8⟩
      exact ⟨h8, (mem_filter.mp hc).2.2⟩
    · rintro ⟨h8, hG⟩
      exact ⟨_, mem_filter.mpr ⟨mem_range.mpr hlt, hcop, hG⟩, rfl, h8⟩
  -- Half of them have `r_(N+1)` as a nonsquare, where the attaining rule is correct.
  have hQH : HasPrimeDensity (fun p ↦ ((2 < p ∧ 2 < leastNonresidue p) ∧
      ¬(G (p % m) ↔ firstMissingRule N (p % m))) ∧ ¬IsSquare ((oddPrime N : ℕ) : ZMod p))
      ((∑ c ∈ J, α c) / 2) := by
    rw [sum_div]
    refine (HasPrimeDensity.sum (P := fun p ↦ ∃ c ∈ J, p % m = c ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧
      ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) J
      (fun c hc ↦ (hα c (mem_filter.mp hc).2.1).2)
      (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1) (fun p _ ↦ Iff.rfl)).congr_finite E
      fun p hp hpE ↦ ?_
    obtain ⟨-, hcop, hlt⟩ := hout hp hpE
    rw [eligible_iff_mod_eight hp]
    constructor
    · rintro ⟨c, hc, rfl, h8, hns⟩
      exact ⟨⟨h8, (mem_filter.mp hc).2.2⟩, hns⟩
    · rintro ⟨⟨h8, hG⟩, hns⟩
      exact ⟨_, mem_filter.mpr ⟨mem_range.mpr hlt, hcop, hG⟩, rfl, h8, hns⟩
  have hQnH := hQ.and_not hQH
  have hlim := (((tendsto_modulusDisagreement_firstMissingRule hm hK h4).add
    (hQH.tendsto_div hasPrimeDensity_eligible (by norm_num))).sub
    (hQnH.tendsto_div hasPrimeDensity_eligible (by norm_num))).sub
    (tendsto_const_div_primeCount_eligible (2 * #E))
  have hval : optimalError N + (∑ c ∈ J, α c) / 2 / (1 / 2) -
      ((∑ c ∈ J, α c) - (∑ c ∈ J, α c) / 2) / (1 / 2) - 0 = optimalError N := by ring
  rw [hval] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hb)] with X hX
  refine hX.trans_le ?_
  unfold modulusDisagreement
  -- Compare the counts of mistakes of `G` and of the attaining rule.
  have r₁ : (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) X : ℝ) +
      primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬¬(G (p % m) ↔ firstMissingRule N (p % m))) X =
      primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
        (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X := by
    exact_mod_cast primeCount_and_add_primeCount_and_not _ _ X
  have r₂ : (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) X : ℝ) +
      primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬¬(G (p % m) ↔ firstMissingRule N (p % m))) X =
      primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
        (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X := by
    exact_mod_cast primeCount_and_add_primeCount_and_not _ _ X
  have r₃ : (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬¬(G (p % m) ↔ firstMissingRule N (p % m))) X : ℝ) =
      primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬¬(G (p % m) ↔ firstMissingRule N (p % m))) X := by
    exact_mod_cast primeCount_congr (fun p _ ↦ and_congr_left fun hq ↦ by
      rw [not_not.mp hq]) X
  have r₄ : (primeCount (fun p ↦ ((2 < p ∧ 2 < leastNonresidue p) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) ∧
        ¬IsSquare ((oddPrime N : ℕ) : ZMod p)) X : ℝ) ≤
      primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) X + #E := by
    refine mod_cast primeCount_le_add E (fun p hp hpE ↦ ?_) X
    rintro ⟨⟨he, hG⟩, hns⟩
    have hr := firstMissingRule_mod_iff_of_not_isSquare hK h4 hp (hout hp hpE).1 he hns
    exact ⟨⟨he.1, he.2, by tauto⟩, hG⟩
  have r₅ : (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p ∧
        (firstMissingRule N (p % m) ↔ ¬leastNonresidue p % 4 = 3)) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) X : ℝ) ≤
      primeCount (fun p ↦ ((2 < p ∧ 2 < leastNonresidue p) ∧
        ¬(G (p % m) ↔ firstMissingRule N (p % m))) ∧
        ¬¬IsSquare ((oddPrime N : ℕ) : ZMod p)) X + #E := by
    refine mod_cast primeCount_le_add E (fun p hp hpE ↦ ?_) X
    rintro ⟨⟨h₁, h₂, hw⟩, hG⟩
    refine ⟨⟨⟨h₁, h₂⟩, hG⟩, fun hns ↦ ?_⟩
    have hr := firstMissingRule_mod_iff_of_not_isSquare hK h4 hp (hout hp hpE).1 ⟨h₁, h₂⟩ hns
    tauto
  rw [← add_div, ← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end LowerBound

section Classification

/-- The number of odd primes revealed by `m` before the first missing one exists and is unique. -/
theorem existsUnique_isFirstMissing {m : ℕ} (hm : 0 < m) : ∃! N, IsFirstMissing m N := by
  classical
  by_cases h4 : 4 ∣ m
  · have hex : ∃ N, ¬oddPrime N ∣ m := ⟨m + 1, fun h ↦ by
      have h₁ := Nat.le_of_dvd hm h
      have h₂ : m + 1 ≤ oddPrime (m + 1) := oddPrime_strictMono.id_le (m + 1)
      omega⟩
    refine ⟨Nat.find hex, Or.inr ⟨h4, fun k hk ↦ not_not.mp (Nat.find_min hex hk),
      Nat.find_spec hex⟩, ?_⟩
    rintro N (⟨h, -⟩ | ⟨-, h₁, h₂⟩)
    · exact absurd h4 h
    · refine le_antisymm ?_ (Nat.find_min' hex h₂)
      by_contra h
      exact Nat.find_spec hex (h₁ _ (not_le.mp h))
  · refine ⟨0, Or.inl ⟨h4, rfl⟩, ?_⟩
    rintro N (⟨-, rfl⟩ | ⟨h, -⟩)
    · rfl
    · exact absurd h h4

/-- **Classification of the sharp error for every positive modulus.** The first missing length
`N` is unique, every rule on `P mod m` has eventual error above any `b` below
`2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})`, and `firstMissingRule N` attains it. -/
theorem classification_modulusDisagreement : ∀ m : ℕ, 0 < m →
    (∃! N : ℕ, IsFirstMissing m N) ∧ ∀ N : ℕ, IsFirstMissing m N →
      ((∀ G : ℕ → Prop, ∀ b < (1 / 2) ^ N * min (binaryTail rokickiDigit N)
        (1 - binaryTail rokickiDigit N), ∀ᶠ X in atTop, b < modulusDisagreement m G X) ∧
      ∃ G : ℕ → Prop, Tendsto (modulusDisagreement m G) atTop
        (𝓝 ((1 / 2) ^ N * min (binaryTail rokickiDigit N) (1 - binaryTail rokickiDigit N)))) :=
  fun _ hm ↦ ⟨existsUnique_isFirstMissing hm, fun _ hN ↦
    ⟨fun G _ hb ↦ eventually_lt_modulusDisagreement hm hN G hb,
      ⟨_, tendsto_modulusDisagreement_firstMissingRule hm hN.forall_dvd hN.four_dvd⟩⟩⟩

end Classification

section Limit

/-- **Every rule has a limiting error.** For every positive `m` and every rule `G` on `P mod m`,
the fraction of eligible primes misclassified by `G` converges. -/
theorem exists_tendsto_modulusDisagreement {m : ℕ} (hm : 0 < m) (G : ℕ → Prop) :
    ∃ l, Tendsto (modulusDisagreement m G) atTop (𝓝 l) := by
  classical
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have heL : optimalError L < ε / 4 := by
    have hI := binaryTail_rokickiDigit_mem_Ioo L
    have hmin : min (binaryTail rokickiDigit L) (1 - binaryTail rokickiDigit L) ≤ 1 :=
      (min_le_left _ _).trans hI.2.le
    calc optimalError L ≤ (1 / 2) ^ L * 1 := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ < ε / 4 := by rwa [mul_one]
  have hn : 0 < m * predictionModulus L := Nat.mul_pos hm (predictionModulus_pos L)
  have h8n : 8 ∣ m * predictionModulus L :=
    dvd_mul_of_dvd_right (dvd_mul_right 8 _) m
  have hmn : m ∣ m * predictionModulus L := dvd_mul_right m _
  have hQn : predictionModulus L ∣ m * predictionModulus L := dvd_mul_left _ m
  -- Replacing the target by the optimal rule modulo `8 r₁ ⋯ r_L` gives a periodic disagreement.
  have hrep := ((hasPrimeDensity_mod_mem hn fun d ↦ (d % 8 = 1 ∨ d % 8 = 7) ∧
      (G (d % m) ↔ ¬optimalRule L (d % predictionModulus L))).congr_finite
      (Q := fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
        (G (p % m) ↔ ¬optimalRule L (p % predictionModulus L))) ∅ fun p hp _ ↦ by
      rw [eligible_iff_mod_eight hp, Nat.mod_mod_of_dvd _ h8n, Nat.mod_mod_of_dvd _ hmn,
        Nat.mod_mod_of_dvd _ hQn]).tendsto_div hasPrimeDensity_eligible (by norm_num)
  have hopt := tendsto_disagreement_optimalRule L
  have hclose (X : ℕ) : |modulusDisagreement m G X -
      (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
        (G (p % m) ↔ ¬optimalRule L (p % predictionModulus L))) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X| ≤
      (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
        (optimalRule L (p % predictionModulus L) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X := by
    have a₁ : (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
          (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) ≤
        primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
          (G (p % m) ↔ ¬optimalRule L (p % predictionModulus L))) X +
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
          (optimalRule L (p % predictionModulus L) ↔ ¬leastNonresidue p % 4 = 3)) X :=
      mod_cast primeCount_le_primeCount_add_primeCount (fun p _ ⟨hA, hB, hg⟩ ↦ by
        by_cases hot : optimalRule L (p % predictionModulus L) ↔ ¬leastNonresidue p % 4 = 3
        · exact Or.inr ⟨hA, hB, hot⟩
        · exact Or.inl ⟨⟨hA, hB⟩, hg.trans (not_iff.mp hot).symm⟩) X
    have a₂ : (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
          (G (p % m) ↔ ¬optimalRule L (p % predictionModulus L))) X : ℝ) ≤
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
          (G (p % m) ↔ ¬leastNonresidue p % 4 = 3)) X +
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
          (optimalRule L (p % predictionModulus L) ↔ ¬leastNonresidue p % 4 = 3)) X :=
      mod_cast primeCount_le_primeCount_add_primeCount (fun p _ ⟨⟨hA, hB⟩, hg⟩ ↦ by
        by_cases hot : optimalRule L (p % predictionModulus L) ↔ ¬leastNonresidue p % 4 = 3
        · exact Or.inr ⟨hA, hB, hot⟩
        · exact Or.inl ⟨hA, hB, hg.trans (not_iff.mp hot)⟩) X
    have hD : (0 : ℝ) ≤ primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X :=
      Nat.cast_nonneg _
    unfold modulusDisagreement
    rw [abs_sub_le_iff, ← sub_div, ← sub_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hD,
      div_le_div_of_nonneg_right (by linarith) hD⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hrep.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).and (hopt.eventually (gt_mem_nhds heL)))
  refine ⟨N₀, fun k hk ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hN₀ k hk
  obtain ⟨h₃, h₄⟩ := hN₀ N₀ le_rfl
  rw [Real.dist_eq] at h₁ h₃
  have c₁ := abs_sub_le_iff.mp (hclose k)
  have c₂ := abs_sub_le_iff.mp (hclose N₀)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith [(abs_sub_lt_iff.mp h₁).1, (abs_sub_lt_iff.mp h₃).2]
  · linarith [(abs_sub_lt_iff.mp h₁).2, (abs_sub_lt_iff.mp h₃).1]

end Limit

end RokickiConstant.PNT
