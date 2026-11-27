/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstantPNT.ArbitraryModulusPrediction

/-!
# The limiting error of a congruence rule, class by class

Write `r₁ = 3, r₂ = 5, …` for the odd primes. Call a modulus `L` a *sign modulus of level `K`*
(`IsSignModulus L K`) when `8 ∣ L`, the primes `r₁, …, r_K` divide `L`, and no later odd prime
does. By quadratic reciprocity and the supplementary law, the class of an eligible prime `P`
modulo such an `L` decides the signs of `2, r₁, …, r_K` and says nothing about later signs.

Every reduced class `c` modulo `L` then falls into one of three kinds.

* If `2` is a nonsquare on `c`, no prime of the class is eligible.
* If one of `r₁, …, r_K` is a nonsquare on `c`, the first such prime is the least nonresidue.
  Whether it is `3` modulo `4` is the answer of `firstMissingRule K c` for every prime of the
  class.
* Otherwise the class is *unresolved*. Among its primes, the least nonresidue is `3` modulo `4`
  with relative frequency `E = {2ᴷρ}` (`tendsto_leastNonresidue_class_binaryTail`).

For a rule `F` on the residues modulo `L`, the primes on which it is wrong therefore have density
`(n₁ + n₂ (1 - E) + n₃ E) / φ(L)` (`hasPrimeDensity_wrong`). Here `n₁` counts the classes of the
second kind on which `F` is wrong, and `n₂`, `n₃` count the unresolved classes on which `F` answers
yes and no. The eligible classes make up half of the reduced classes and the unresolved ones a
proportion `2⁻⁽ᴷ⁺¹⁾` (`card_eligibleClasses_div_totient`, `card_unresolvedClasses_div_totient`).

## Main definitions

* `RokickiConstant.PNT.IsSignModulus L K`: `L` reveals exactly the signs of `2, r₁, …, r_K`.
* `RokickiConstant.PNT.reducedClasses L R`: the reduced classes modulo `L` satisfying `R`.
* `RokickiConstant.PNT.resolvedWrongClasses`, `RokickiConstant.PNT.unresolvedYesClasses`,
  `RokickiConstant.PNT.unresolvedNoClasses`: the three counts in the error.

## Main statements

* `RokickiConstant.PNT.hasPrimeDensity_wrong`: the density of the misclassified primes.
* `RokickiConstant.PNT.tendsto_modulusDisagreement_of_isSignModulus`: the limiting error of a
  rule on `P mod m` for every `m ∣ L`.
* `RokickiConstant.PNT.card_eligibleClasses_div_totient` and
  `RokickiConstant.PNT.card_unresolvedClasses_div_totient`: the class proportions.

## Tags

least quadratic nonresidue, quadratic reciprocity, residue class, natural density
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset Real

namespace RokickiConstant.PNT

/-- The modulus `L` reveals exactly the signs of `2, r₁, …, r_K`: it is divisible by `8` and by
the first `K` odd primes, and by no later odd prime. -/
structure IsSignModulus (L K : ℕ) : Prop where
  eight_dvd : 8 ∣ L
  oddPrime_dvd : ∀ k < K, oddPrime k ∣ L
  not_oddPrime_dvd : ∀ k, K ≤ k → ¬oddPrime k ∣ L

namespace IsSignModulus

variable {L K : ℕ}

theorem pos (hL : IsSignModulus L K) : 0 < L :=
  Nat.pos_of_ne_zero fun h ↦ hL.not_oddPrime_dvd K le_rfl (h ▸ dvd_zero _)

theorem four_dvd (hL : IsSignModulus L K) : 4 ∣ L := dvd_trans (by norm_num) hL.eight_dvd

theorem two_dvd (hL : IsSignModulus L K) : 2 ∣ L := dvd_trans (by norm_num) hL.eight_dvd

/-- The canonical modulus `8 r₁ ⋯ r_K` is a sign modulus of level `K`. -/
theorem predictionModulus (K : ℕ) : IsSignModulus (predictionModulus K) K where
  eight_dvd := dvd_mul_right 8 _
  oddPrime_dvd _ hk := oddPrime_dvd_predictionModulus hk
  not_oddPrime_dvd _ hk h := absurd (oddPrime_dvd_predictionModulus_iff.mp h) (not_lt.mpr hk)

/-- Multiplying `8 r₁ ⋯ r_K` by a positive `m ≤ K` gives a sign modulus of level `K`: every odd
prime factor of `m` is at most `m`, so it is among `r₁, …, r_K`. -/
theorem mul_predictionModulus {m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    IsSignModulus (m * RokickiConstant.PNT.predictionModulus K) K where
  eight_dvd := dvd_mul_of_dvd_right (dvd_mul_right 8 _) m
  oddPrime_dvd _ hk := dvd_mul_of_dvd_right (oddPrime_dvd_predictionModulus hk) m
  not_oddPrime_dvd k hk h := by
    rcases (Nat.Prime.dvd_mul (prime_oddPrime k)).mp h with h | h
    · have h₁ := Nat.le_of_dvd hm h
      have h₂ : k + 3 ≤ oddPrime k := Nat.add_two_le_nth_prime (k + 1)
      omega
    · exact absurd (oddPrime_dvd_predictionModulus_iff.mp h) (not_lt.mpr hk)

end IsSignModulus

open Classical in
/-- The reduced classes modulo `L` satisfying `R`. -/
noncomputable def reducedClasses (L : ℕ) (R : ℕ → Prop) : Finset ℕ :=
  {c ∈ range L | c.Coprime L ∧ R c}

/-- The classes on which `2` is a square and one of `r₁, …, r_K` is not, and on which the rule `F`
disagrees with the first nonsquare. -/
noncomputable def resolvedWrongClasses (L K : ℕ) (F : ℕ → Prop) : Finset ℕ :=
  reducedClasses L fun c ↦
    classSign c 0 ∧ ¬(∀ k < K, classSign c (k + 1)) ∧ (F c ↔ ¬firstMissingRule K c)

/-- The unresolved classes on which the rule `F` answers yes. -/
noncomputable def unresolvedYesClasses (L K : ℕ) (F : ℕ → Prop) : Finset ℕ :=
  reducedClasses L fun c ↦ classSign c 0 ∧ (∀ k < K, classSign c (k + 1)) ∧ F c

/-- The unresolved classes on which the rule `F` answers no. -/
noncomputable def unresolvedNoClasses (L K : ℕ) (F : ℕ → Prop) : Finset ℕ :=
  reducedClasses L fun c ↦ classSign c 0 ∧ (∀ k < K, classSign c (k + 1)) ∧ ¬F c

section Class

variable {L K c p : ℕ}

/-- A prime in a reduced class is coprime to the modulus. -/
theorem coprime_of_mod_eq (hc : c.Coprime L) (hpc : p % L = c) : p.Coprime L :=
  coprime_mod_iff.mp (hpc ▸ hc)

/-- A prime in a reduced class modulo an even modulus is odd. -/
theorem ne_two_of_mod_eq (h2 : 2 ∣ L) (hc : c.Coprime L) (hpc : p % L = c) : p ≠ 2 := by
  rintro rfl
  have := Nat.Coprime.eq_one_of_dvd (coprime_of_mod_eq hc hpc) h2
  omega

/-- Eligibility of a prime is decided by its class modulo a multiple of `8`. -/
theorem eligible_iff_classSign_zero (h8 : 8 ∣ L) (hp : p.Prime) (hpc : p % L = c) :
    (2 < p ∧ 2 < leastNonresidue p) ↔ classSign c 0 := by
  rw [eligible_iff_mod_eight hp, classSign, ← hpc, Nat.mod_mod_of_dvd _ h8]

/-- The sign of an odd prime `r_(k+1)` dividing the modulus is decided by the class. -/
theorem classSign_succ_iff {k : ℕ} (h4 : 4 ∣ L) (hk : oddPrime k ∣ L) (hp : p.Prime)
    (hc : c.Coprime L) (hpc : p % L = c) :
    classSign c (k + 1) ↔ IsSquare ((oddPrime k : ℕ) : ZMod p) := by
  have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
  have hpL := coprime_of_mod_eq hc hpc
  have hp2 : p ≠ 2 := ne_two_of_mod_eq (dvd_trans (by norm_num) h4) hc hpc
  have hpr : p ≠ oddPrime k := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hpL hk)
  rw [classSign, isSquare_iff_of_mod_eq h4 (prime_oddPrime k) (by omega) hk hp hp2 hpr hpc]

/-- On a class where one of `r₁, …, r_K` is a nonsquare, the least nonresidue is `3` modulo `4`
exactly when `firstMissingRule K` answers yes. -/
theorem mod_four_iff_firstMissingRule (hL : IsSignModulus L K) (hp : p.Prime)
    (hc : c.Coprime L) (hpc : p % L = c) (he : classSign c 0)
    (hres : ¬∀ k < K, classSign c (k + 1)) :
    leastNonresidue p % 4 = 3 ↔ firstMissingRule K c := by
  have : Fact p.Prime := ⟨hp⟩
  have hpL := coprime_of_mod_eq hc hpc
  have hpm : ¬p ∣ L := fun h ↦ hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hpL h)
  simp only [not_forall] at hres
  obtain ⟨k, hk, hns⟩ := hres
  have hns' := mt (classSign_succ_iff hL.four_dvd (hL.oddPrime_dvd k hk) hp hc hpc).mpr hns
  have hle : leastNonresidue p ≤ oddPrime K :=
    (leastNonresidue_le (oddPrime_pos k) hns').trans (oddPrime_strictMono hk).le
  rw [← hpc, firstMissingRule_mod_iff hL.oddPrime_dvd (fun _ ↦ hL.four_dvd) hp hpm
    ((eligible_iff_classSign_zero hL.eight_dvd hp hpc).mpr he), min_eq_left hle]

/-- On an unresolved class the least nonresidue is `3` modulo `4` with relative frequency
`{2ᴷρ}`. -/
theorem tendsto_unresolved_binaryTail (hL : IsSignModulus L K) (hc : c < L) (hcop : c.Coprime L)
    (he : classSign c 0) (hu : ∀ k < K, classSign c (k + 1)) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % L = c ∧ leastNonresidue p % 4 = 3) X : ℝ) /
      primeCount (· % L = c) X) atTop (𝓝 (binaryTail rokickiDigit K)) := by
  refine tendsto_leastNonresidue_class_binaryTail hL.four_dvd hc hcop hL.not_oddPrime_dvd ?_
  intro p hp hpc i hi
  have : Fact p.Prime := ⟨hp⟩
  rcases i with _ | k
  · rw [Nat.nth_prime_zero_eq_two, Nat.cast_ofNat,
      ZMod.exists_sq_eq_two_iff (ne_two_of_mod_eq hL.two_dvd hcop hpc)]
    simpa only [classSign, ← hpc, Nat.mod_mod_of_dvd _ hL.eight_dvd] using he
  · exact (classSign_succ_iff hL.four_dvd (hL.oddPrime_dvd k (by omega)) hp hcop hpc).mp
      (hu k (by omega))

end Class

section Density

/-- The predicate false at every prime has density `0`. -/
theorem hasPrimeDensity_false : HasPrimeDensity (fun _ ↦ False) 0 := by
  refine tendsto_const_nhds.congr fun X ↦ ?_
  simp [primeCount]

/-- A sum of a constant over the reduced classes satisfying `R` counts them. -/
theorem sum_ite_reducedClasses (L : ℕ) (R : ℕ → Prop) [DecidablePred R] (x : ℝ) :
    ∑ c ∈ range L with c.Coprime L, (if R c then x else 0) = #(reducedClasses L R) * x := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, reducedClasses]
  congr 3
  ext c
  simp

/-- Enlarging the defining predicate enlarges the set of reduced classes. -/
theorem reducedClasses_mono {L : ℕ} {P Q : ℕ → Prop} (h : ∀ c, P c → Q c) :
    reducedClasses L P ⊆ reducedClasses L Q := by
  intro c hc
  simp only [reducedClasses, mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, h c hc.2.2⟩

/-- Splitting the reduced classes satisfying `P` along a second predicate `R`. -/
theorem card_reducedClasses_add_card_reducedClasses (L : ℕ) {P Q Q' R : ℕ → Prop}
    (hQ : ∀ c, Q c ↔ P c ∧ R c) (hQ' : ∀ c, Q' c ↔ P c ∧ ¬R c) :
    #(reducedClasses L Q) + #(reducedClasses L Q') = #(reducedClasses L P) := by
  classical
  rw [← card_filter_add_card_filter_not (s := reducedClasses L P) R]
  congr 2 <;> ext c <;> simp only [reducedClasses, mem_filter, hQ, hQ'] <;> tauto

variable {L K : ℕ}

/-- **The error of a rule, class by class.** For a sign modulus `L` of level `K` and a rule `F` on
the residues modulo `L`, the eligible primes on which `F` disagrees with whether the least
nonresidue is `3` modulo `4` have density `(n₁ + n₂ (1 - E) + n₃ E) / φ(L)`, where `E = {2ᴷρ}`. -/
theorem hasPrimeDensity_wrong (hL : IsSignModulus L K) (F : ℕ → Prop) :
    HasPrimeDensity (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (F (p % L) ↔ ¬leastNonresidue p % 4 = 3))
      ((#(resolvedWrongClasses L K F) + #(unresolvedYesClasses L K F) *
        (1 - binaryTail rokickiDigit K) + #(unresolvedNoClasses L K F) *
        binaryTail rokickiDigit K) / L.totient) := by
  classical
  set E := binaryTail rokickiDigit K
  set W : ℕ → Prop := fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
    (F (p % L) ↔ ¬leastNonresidue p % 4 = 3) with hW
  set R₁ : ℕ → Prop := fun c ↦
    classSign c 0 ∧ ¬(∀ k < K, classSign c (k + 1)) ∧ (F c ↔ ¬firstMissingRule K c)
  set R₂ : ℕ → Prop := fun c ↦ classSign c 0 ∧ (∀ k < K, classSign c (k + 1)) ∧ F c
  set R₃ : ℕ → Prop := fun c ↦ classSign c 0 ∧ (∀ k < K, classSign c (k + 1)) ∧ ¬F c
  set w : ℕ → ℝ := fun c ↦
    ((if R₁ c then 1 else 0) + (if R₂ c then 1 - E else 0) + (if R₃ c then E else 0)) /
      L.totient
  have hφ : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.mpr hL.pos
  have hclass : ∀ c ∈ (range L).filter (·.Coprime L),
      HasPrimeDensity (fun p ↦ p % L = c ∧ W p) (w c) := by
    intro c hcmem
    obtain ⟨hc, hcop⟩ := mem_filter.mp hcmem
    rw [mem_range] at hc
    have hcl := hasPrimeDensity_mod hL.pos hcop hc
    -- Reduce the misclassification at the primes of the class to a statement about the class.
    have hred (p : ℕ) (hp : p.Prime) (hpc : p % L = c) :
        W p ↔ classSign c 0 ∧ (F c ↔ ¬leastNonresidue p % 4 = 3) := by
      rw [hW]
      dsimp only
      rw [← and_assoc, eligible_iff_classSign_zero hL.eight_dvd hp hpc, hpc]
    by_cases he : classSign c 0
    swap
    · have hw : w c = 0 := by simp [w, R₁, R₂, R₃, he]
      rw [hw]
      refine hasPrimeDensity_false.congr_finite ∅ fun p hp _ ↦ ?_
      simp only [false_iff, not_and]
      intro hpc hWp
      exact he ((hred p hp hpc).mp hWp).1
    by_cases hu : ∀ k < K, classSign c (k + 1)
    · have hY := HasPrimeDensity.of_tendsto_div hcl (by positivity)
        (tendsto_unresolved_binaryTail hL hc hcop he hu)
      by_cases hF : F c
      · have hw : w c = 1 / L.totient - E * (1 / L.totient) := by
          have h₁ : ¬R₁ c := fun h ↦ h.2.1 hu
          have h₃ : ¬R₃ c := fun h ↦ h.2.2 hF
          simp only [w, h₁, show R₂ c from ⟨he, hu, hF⟩, h₃, ↓reduceIte]
          ring
        rw [hw]
        refine (hcl.and_not hY).congr_finite ∅ fun p hp _ ↦ and_congr_right fun hpc ↦ ?_
        rw [hred p hp hpc]
        simp [he, hF]
      · have hw : w c = E * (1 / L.totient) := by
          have h₁ : ¬R₁ c := fun h ↦ h.2.1 hu
          have h₂ : ¬R₂ c := fun h ↦ hF h.2.2
          simp only [w, h₁, h₂, show R₃ c from ⟨he, hu, hF⟩, ↓reduceIte]
          ring
        rw [hw]
        refine hY.congr_finite ∅ fun p hp _ ↦ and_congr_right fun hpc ↦ ?_
        rw [hred p hp hpc]
        simp [he, hF]
    · by_cases hF : F c ↔ ¬firstMissingRule K c
      · have hw : w c = 1 / L.totient := by
          have h₂ : ¬R₂ c := fun h ↦ hu h.2.1
          have h₃ : ¬R₃ c := fun h ↦ hu h.2.1
          simp only [w, show R₁ c from ⟨he, hu, hF⟩, h₂, h₃, ↓reduceIte]
          ring
        rw [hw]
        refine hcl.congr_finite ∅ fun p hp _ ↦ ?_
        constructor
        · intro hpc
          refine ⟨hpc, (hred p hp hpc).mpr ⟨he, ?_⟩⟩
          rw [mod_four_iff_firstMissingRule hL hp hcop hpc he hu]
          exact hF
        · exact fun h ↦ h.1
      · have hw : w c = 0 := by
          have h₁ : ¬R₁ c := fun h ↦ hF h.2.2
          have h₂ : ¬R₂ c := fun h ↦ hu h.2.1
          have h₃ : ¬R₃ c := fun h ↦ hu h.2.1
          simp only [w, h₁, h₂, h₃, ↓reduceIte]
          ring
        rw [hw]
        refine hasPrimeDensity_false.congr_finite ∅ fun p hp _ ↦ ?_
        simp only [false_iff, not_and]
        intro hpc hWp
        rw [hred p hp hpc, mod_four_iff_firstMissingRule hL hp hcop hpc he hu] at hWp
        exact hF hWp.2
  have h := HasPrimeDensity.sum _ hclass (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1)
    (fun p _ ↦ Iff.rfl)
  have hval : ∑ c ∈ range L with c.Coprime L, w c =
      (#(resolvedWrongClasses L K F) + #(unresolvedYesClasses L K F) * (1 - E) +
        #(unresolvedNoClasses L K F) * E) / L.totient := by
    simp only [w]
    rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_ite_reducedClasses,
      sum_ite_reducedClasses, sum_ite_reducedClasses, mul_one]
    rfl
  rw [hval] at h
  refine h.congr_finite (range (L + 1)) fun p hp hpE ↦ ?_
  have hlt : L < p := by simpa using hpE
  constructor
  · rintro ⟨c, -, rfl, hWp⟩
    exact hWp
  · intro hWp
    exact ⟨p % L, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL.pos),
      coprime_mod_of_lt hp hL.pos hlt⟩, rfl, hWp⟩

/-- **The limiting error of a rule on `P mod m`.** For `m` dividing a sign modulus `L` of level `K`,
the error of the rule `G` applied to `P mod m` tends to twice the density of
`hasPrimeDensity_wrong`, for the rule `c ↦ G (c % m)` on the residues modulo `L`. -/
theorem tendsto_modulusDisagreement_of_isSignModulus (hL : IsSignModulus L K) {m : ℕ}
    (hm : m ∣ L) (G : ℕ → Prop) :
    Tendsto (modulusDisagreement m G) atTop
      (𝓝 (2 * ((#(resolvedWrongClasses L K fun c ↦ G (c % m)) +
        #(unresolvedYesClasses L K fun c ↦ G (c % m)) * (1 - binaryTail rokickiDigit K) +
        #(unresolvedNoClasses L K fun c ↦ G (c % m)) * binaryTail rokickiDigit K) /
        L.totient))) := by
  have h := ((hasPrimeDensity_wrong hL fun c ↦ G (c % m)).congr_finite ∅ fun p _ _ ↦ by
    rw [Nat.mod_mod_of_dvd _ hm]).tendsto_div hasPrimeDensity_eligible (by norm_num)
  rw [div_div_eq_mul_div, div_one, mul_comm] at h
  exact h

/-- The eligible classes are half of the reduced classes modulo a multiple of `8`. -/
theorem card_eligibleClasses_div_totient (h8 : 8 ∣ L) (hL : 0 < L) :
    (#(reducedClasses L fun c ↦ classSign c 0) : ℝ) / L.totient = 1 / 2 := by
  classical
  have h := (hasPrimeDensity_mod_mem hL fun c ↦ classSign c 0).congr_finite
    (Q := fun p ↦ 2 < p ∧ 2 < leastNonresidue p) ∅ fun p hp _ ↦
    (eligible_iff_classSign_zero h8 hp rfl).symm
  refine (tendsto_nhds_unique h hasPrimeDensity_eligible).symm.trans ?_ |>.symm
  rw [reducedClasses]

/-- The unresolved classes are a proportion `2⁻⁽ᴷ⁺¹⁾` of the reduced classes modulo a sign
modulus of level `K`. -/
theorem card_unresolvedClasses_div_totient (hL : IsSignModulus L K) :
    (#(reducedClasses L fun c ↦ classSign c 0 ∧ ∀ k < K, classSign c (k + 1)) : ℝ) /
      L.totient = (1 / 2) ^ (K + 1) := by
  classical
  set S : Finset ℕ := (range K).image oddPrime
  have hcard : #S = K := by rw [card_image_of_injective _ oddPrime_strictMono.injective, card_range]
  have hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ 8 := by
    intro s hs
    obtain ⟨k, -, rfl⟩ := mem_image.mp hs
    have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
    refine ⟨prime_oddPrime k, by omega, fun hdvd ↦ ?_⟩
    have := (Nat.prime_dvd_prime_iff_eq (prime_oddPrime k) Nat.prime_two).mp
      ((prime_oddPrime k).dvd_of_dvd_pow (n := 3) (by norm_num; exact hdvd))
    omega
  -- The density of the primes with `2, r₁, …, r_K` all squares, by the sign law.
  have hR := HasPrimeDensity.sum (P := fun p ↦ (p % 8 = 1 ∨ p % 8 = 7) ∧
      ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ True)) {1, 7}
    (fun j hj ↦ hasPrimeDensity_signs S (fun _ ↦ True) 8 j (by norm_num)
      (by simp only [mem_insert, mem_singleton] at hj; omega)
      (by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> decide) hS)
    (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1)
    (fun p _ ↦ by simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto)
  rw [sum_const, card_pair (by norm_num), nsmul_eq_mul, show Nat.totient 8 = 4 by decide,
    hcard] at hR
  have h := (hasPrimeDensity_mod_mem hL.pos fun c ↦
      classSign c 0 ∧ ∀ k < K, classSign c (k + 1)).congr_finite
    (Q := fun p ↦ (p % 8 = 1 ∨ p % 8 = 7) ∧ ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ True))
    (range (L + 1)) fun p hp hpE ↦ by
      have hlt : L < p := by simpa using hpE
      have hcop := coprime_mod_of_lt hp hL.pos hlt
      simp only [S, mem_image, mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        iff_true]
      rw [classSign, Nat.mod_mod_of_dvd _ hL.eight_dvd]
      refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
      exact classSign_succ_iff hL.four_dvd (hL.oddPrime_dvd k hk) hp hcop rfl
  have he := tendsto_nhds_unique h hR
  rw [reducedClasses]
  convert he using 1
  · congr! 3
    ext c
    simp only [mem_filter]
  · rw [pow_succ, one_div_pow]
    field_simp
    ring

end Density

end RokickiConstant.PNT
