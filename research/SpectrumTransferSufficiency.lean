/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.SpectrumTransferTargets
import RokickiConstantPNT.ClassErrorLaw

/-!
# Every admissible value is the limiting error of a deterministic rule

Fix `N`, a denominator `d > 0` and numerators `a, b ≤ d`. Put `K = N + d` and `Q = Q_K`. Every
prime factor of `d` divides `Q`, so `d Q` is a sign modulus of level `K` and every reduced class
modulo `d Q` is uniquely `γ + j Q` with `γ` a reduced class modulo `Q` and `j < d`
(`card_reducedClasses_mul`). The class `γ + j Q` reveals the same signs as `γ`
(`classSign_add_mul`), so the index `j` is independent of the least nonresidue. The rule
`liftRule N d a b` flips the correct answer on the classes resolved by `2, r₁, …, r_N` when
`j < a`, and answers yes on the other eligible classes when `j < b`.

Counting the classes modulo `d Q` with `hasPrimeDensity_wrong` gives the error as a combination of
three proportions of classes modulo `Q`. The same proportions arise when two auxiliary rules,
which read only the first `N` signs, are analysed at levels `N` and `K`. Comparing the two limits
identifies them with `2⁻⁽ᴺ⁺¹⁾ (1 - {2ᴺρ})`, `2⁻⁽ᴺ⁺¹⁾ {2ᴺρ}` and `(1 - 2⁻ᴺ) / 2`. Hence the lift
rule has limiting error `mixedError N (a / d) (b / d)` (`liftRealizes_proof`). Combined with the
arithmetic classification `mixtureRange_proof`, every admissible value is attained
(`errorSufficiency_proof`).
-/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

section Signs

/-- Reducing modulo a sign modulus does not change the predicted sign of `2` or of `r_(k+1)` for a
prime `r_(k+1)` dividing it. -/
theorem classSign_mod {x Q i : ℕ} (h8 : 8 ∣ Q) (hi : ∀ k, i = k + 1 → oddPrime k ∣ Q) :
    classSign (x % Q) i ↔ classSign x i := by
  rcases i with _ | k
  · simp only [classSign, Nat.mod_mod_of_dvd _ h8]
  · have hr := hi k rfl
    have h4 : 4 ∣ Q := dvd_trans (by norm_num) h8
    have hcast : ((x % Q : ℕ) : ZMod (oddPrime k)) = x :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hr)
    simp only [classSign, hcast, Nat.mod_mod_of_dvd _ h4]

/-- A lift `γ + j Q` of a class `γ < Q` predicts the same signs as `γ`. -/
theorem classSign_add_mul {γ j Q i : ℕ} (hγ : γ < Q) (h8 : 8 ∣ Q)
    (hi : ∀ k, i = k + 1 → oddPrime k ∣ Q) : classSign (γ + j * Q) i ↔ classSign γ i := by
  rw [← classSign_mod h8 hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hγ]

/-- The rule `firstMissingRule N` only reads the signs of `r₁, …, r_N`. -/
theorem firstMissingRule_congr {N c c' : ℕ}
    (h : ∀ k < N, classSign c (k + 1) ↔ classSign c' (k + 1)) :
    firstMissingRule N c ↔ firstMissingRule N c' := by
  unfold firstMissingRule
  constructor
  · rintro (⟨k, hk, h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨k, hk, fun h' ↦ h₁ ((h k hk).mpr h'),
        fun j hj ↦ (h j (by omega)).mp (h₂ j hj), h₃⟩
    · exact Or.inr ⟨fun k hk ↦ (h k hk).mp (h₁ k hk), h₂⟩
  · rintro (⟨k, hk, h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨k, hk, fun h' ↦ h₁ ((h k hk).mp h'),
        fun j hj ↦ (h j (by omega)).mpr (h₂ j hj), h₃⟩
    · exact Or.inr ⟨fun k hk ↦ (h k hk).mpr (h₁ k hk), h₂⟩

/-- If `r_(k+1)` is the first predicted nonsquare, `firstMissingRule N` answers whether it is `3`
modulo `4`, for every `N > k`. -/
theorem firstMissingRule_iff_of_first {N c k : ℕ} (hk : k < N) (hns : ¬classSign c (k + 1))
    (hsq : ∀ j < k, classSign c (j + 1)) : firstMissingRule N c ↔ oddPrime k % 4 = 3 := by
  unfold firstMissingRule
  constructor
  · rintro (⟨k', hk', h₁, h₂, h₃⟩ | ⟨h₁, -⟩)
    · rcases lt_trichotomy k' k with h | rfl | h
      · exact absurd (hsq k' h) h₁
      · exact h₃
      · exact absurd (h₂ k h) hns
    · exact absurd (h₁ k hk) hns
  · exact fun h ↦ Or.inl ⟨k, hk, hns, hsq, h⟩

/-- Once one of `r₁, …, r_N` is a predicted nonsquare, reading more signs does not change the
answer of `firstMissingRule`. -/
theorem firstMissingRule_iff_of_not_forall {N K c : ℕ} (hNK : N ≤ K)
    (hres : ¬∀ k < N, classSign c (k + 1)) : firstMissingRule N c ↔ firstMissingRule K c := by
  classical
  have hex : ∃ k, k < N ∧ ¬classSign c (k + 1) := by
    simp only [not_forall] at hres
    obtain ⟨k, hk, h⟩ := hres
    exact ⟨k, hk, h⟩
  have hk := Nat.find_spec hex
  have hsq : ∀ j < Nat.find hex, classSign c (j + 1) := fun j hj ↦ by
    by_contra h
    exact Nat.find_min hex hj ⟨by have := hk.1; omega, h⟩
  rw [firstMissingRule_iff_of_first hk.1 hk.2 hsq,
    firstMissingRule_iff_of_first (by have := hk.1; omega) hk.2 hsq]

end Signs

section Lift

/-- Reduced classes with equivalent defining predicates below the modulus coincide. -/
theorem reducedClasses_congr {L : ℕ} {P P' : ℕ → Prop} (h : ∀ c < L, P c ↔ P' c) :
    reducedClasses L P = reducedClasses L P' := by
  ext c
  simp only [reducedClasses, mem_filter, mem_range]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, (h c h₁).mp h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, (h c h₁).mpr h₃⟩⟩

/-- A sum of a constant over the reduced classes satisfying `R` counts them, in `ℕ`. -/
theorem sum_ite_reducedClasses_nat (L : ℕ) (R : ℕ → Prop) [DecidablePred R] (x : ℕ) :
    ∑ c ∈ range L with c.Coprime L, (if R c then x else 0) = #(reducedClasses L R) * x := by
  classical
  rw [← sum_filter, sum_const, smul_eq_mul, filter_filter, reducedClasses]
  congr 3

open Classical in
/-- **Reduced lifts.** If every prime factor of `d` divides `Q`, the reduced classes modulo `d Q`
are exactly the lifts `γ + j Q` of the reduced classes `γ` modulo `Q`, with `j < d`. -/
theorem card_reducedClasses_mul {d Q : ℕ} (hQ : 0 < Q)
    (hrad : ∀ q, q.Prime → q ∣ d → q ∣ Q) (P : ℕ → Prop) :
    #(reducedClasses (d * Q) P) =
      ∑ γ ∈ range Q with γ.Coprime Q, #{j ∈ range d | P (γ + j * Q)} := by
  classical
  have hcop (γ j : ℕ) : (γ + j * Q).Coprime (d * Q) ↔ γ.Coprime Q := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_add_mul_right_left]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.coprime_of_dvd fun q hq hqx hqd ↦ ?_, h⟩⟩
    have hqQ := hrad q hq hqd
    have hqγ : q ∣ γ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqQ j)).mp hqx
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hqγ hqQ)
  set S := (range Q).filter (·.Coprime Q)
  have hprod : ∑ γ ∈ S, #{j ∈ range d | P (γ + j * Q)} =
      #((S ×ˢ range d).filter fun x ↦ P (x.1 + x.2 * Q)) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun γ _ ↦ card_filter _ _
  rw [hprod]
  refine card_nbij' (fun e ↦ (e % Q, e / Q)) (fun x ↦ x.1 + x.2 * Q) ?_ ?_ ?_ ?_
  · intro e he
    simp only [reducedClasses, coe_filter, mem_range, Set.mem_ofPred_eq] at he
    simp only [S, coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq]
    have hmod := Nat.mod_add_div' e Q
    refine ⟨⟨⟨Nat.mod_lt _ hQ, ?_⟩, ?_⟩, by rw [hmod]; exact he.2.2⟩
    · rw [← hcop (e % Q) (e / Q), hmod]
      exact he.2.1
    · exact (Nat.div_lt_iff_lt_mul hQ).mpr he.1
  · rintro ⟨γ, j⟩ hx
    simp only [S, coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at hx
    simp only [reducedClasses, coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, (hcop γ j).mpr hx.1.1.2, hx.2⟩
    have : (j + 1) * Q ≤ d * Q := Nat.mul_le_mul_right Q hx.1.2
    nlinarith [hx.1.1.1]
  · intro e _
    exact Nat.mod_add_div' e Q
  · rintro ⟨γ, j⟩ hx
    simp only [S, coe_filter, mem_product, mem_filter, mem_range, Set.mem_ofPred_eq] at hx
    simp only [Prod.mk.injEq]
    exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1.1.1],
      by rw [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hx.1.1.1, zero_add]⟩

/-- Under the hypothesis of `card_reducedClasses_mul`, `φ(d Q) = d φ(Q)`. -/
theorem totient_mul_of_prime_dvd {d Q : ℕ} (hQ : 0 < Q) (hrad : ∀ q, q.Prime → q ∣ d → q ∣ Q) :
    (d * Q).totient = d * Q.totient := by
  classical
  have htot (n : ℕ) : n.totient = #(reducedClasses n fun _ ↦ True) := by
    rw [Nat.totient_eq_card_coprime, reducedClasses]
    congr 1
    ext c
    simp [Nat.coprime_comm]
  rw [htot, htot, card_reducedClasses_mul hQ hrad, reducedClasses]
  simp [mul_comm d]

end Lift

section Levels

/-- Two moduli giving the same rule on every prime give the same error sequence. -/
theorem modulusDisagreement_congr {m m' : ℕ} {G G' : ℕ → Prop}
    (h : ∀ p, G (p % m) ↔ G' (p % m')) : modulusDisagreement m G = modulusDisagreement m' G' := by
  ext X
  unfold modulusDisagreement
  rw [primeCount_congr fun p _ ↦ by rw [h p]]

variable {N K : ℕ}

/-- A rule reading only the first `N` signs gives the same error at a sign modulus of level `K` and
at `Q_N`, so its two class formulas agree. -/
theorem class_formula_eq {Q : ℕ} (hQ : IsSignModulus Q K) (G : ℕ → Prop)
    (hG : ∀ x, G (x % Q) ↔ G (x % predictionModulus N)) :
    (#(resolvedWrongClasses Q K fun c ↦ G (c % Q)) +
        #(unresolvedYesClasses Q K fun c ↦ G (c % Q)) * (1 - binaryTail rokickiDigit K) +
        #(unresolvedNoClasses Q K fun c ↦ G (c % Q)) * binaryTail rokickiDigit K) /
        (Q.totient : ℝ) =
      (#(resolvedWrongClasses (predictionModulus N) N fun c ↦ G (c % predictionModulus N)) +
        #(unresolvedYesClasses (predictionModulus N) N fun c ↦ G (c % predictionModulus N)) *
          (1 - binaryTail rokickiDigit N) +
        #(unresolvedNoClasses (predictionModulus N) N fun c ↦ G (c % predictionModulus N)) *
          binaryTail rokickiDigit N) / ((predictionModulus N).totient : ℝ) := by
  have h₁ := tendsto_modulusDisagreement_of_isSignModulus hQ dvd_rfl G
  have h₂ := tendsto_modulusDisagreement_of_isSignModulus (IsSignModulus.predictionModulus N)
    dvd_rfl G
  rw [modulusDisagreement_congr hG] at h₁
  have := tendsto_nhds_unique h₁ h₂
  linarith

end Levels

section Realization

/-- Every prime factor of `d` divides `Q_(N+d)`: it is `2` or an odd prime at most `d`. -/
theorem dvd_predictionModulus_liftLevel {N d q : ℕ} (hd : 0 < d) (hq : q.Prime) (hqd : q ∣ d) :
    q ∣ predictionModulus (liftLevel N d) := by
  by_cases hq2 : q = 2
  · subst hq2
    exact dvd_trans (by norm_num) (dvd_mul_right 8 _)
  have hqle := Nat.le_of_dvd hd hqd
  have hc := Nat.nth_count hq
  rcases hcount : Nat.count Nat.Prime q with _ | k
  · rw [hcount, Nat.nth_prime_zero_eq_two] at hc
    exact absurd hc.symm hq2
  · rw [hcount] at hc
    have hk : oddPrime k = q := hc
    have h₃ : k + 3 ≤ oddPrime k := Nat.add_two_le_nth_prime (k + 1)
    rw [← hk]
    exact oddPrime_dvd_predictionModulus (by unfold liftLevel; omega)

private theorem card_filter_range_congr {d : ℕ} {p q : ℕ → Prop} {_ : DecidablePred p}
    [DecidablePred q] (h : ∀ j < d, p j ↔ q j) : #{j ∈ range d | p j} = #{j ∈ range d | q j} := by
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨hj, hp⟩ ↦ ⟨hj, (h j hj).mp hp⟩, fun ⟨hj, hq⟩ ↦ ⟨hj, (h j hj).mpr hq⟩⟩

private theorem card_filter_lt {d x : ℕ} (hx : x ≤ d) : #{j ∈ range d | j < x} = x := by
  rw [show {j ∈ range d | j < x} = range x by ext j; simp only [mem_filter, mem_range]; omega,
    card_range]

private theorem card_filter_not_lt {d x : ℕ} (hx : x ≤ d) : #{j ∈ range d | ¬j < x} = d - x := by
  have h := card_filter_add_card_filter_not (s := range d) (· < x)
  rw [card_filter_lt hx, card_range] at h
  omega

/-- The class `c` predicts that `r₁, …, r_N` are all squares. -/
def PredictsSquares (N c : ℕ) : Prop := ∀ k < N, classSign c (k + 1)

theorem PredictsSquares.mono {N K c : ℕ} (hNK : N ≤ K) (h : PredictsSquares K c) :
    PredictsSquares N c := fun k hk ↦ h k (by omega)

/-- The eligible classes modulo `Q_K` resolved by `r₁, …, r_N`. -/
noncomputable def resolvedCount (N K : ℕ) : ℕ :=
  #(reducedClasses (predictionModulus K) fun c ↦ classSign c 0 ∧ ¬PredictsSquares N c)

/-- The eligible classes modulo `Q_K` resolved by `r_(N+1), …, r_K` with answer `y`. -/
noncomputable def lateCount (N K : ℕ) (y : Prop) : ℕ :=
  #(reducedClasses (predictionModulus K) fun c ↦
    classSign c 0 ∧ PredictsSquares N c ∧ ¬PredictsSquares K c ∧ (firstMissingRule K c ↔ y))

/-- The unresolved classes modulo `Q_K`. -/
noncomputable def unresolvedCount (K : ℕ) : ℕ :=
  #(reducedClasses (predictionModulus K) fun c ↦ classSign c 0 ∧ PredictsSquares K c)

theorem unresolvedCount_div_totient (K : ℕ) :
    (unresolvedCount K : ℝ) / (predictionModulus K).totient = (1 / 2) ^ (K + 1) :=
  card_unresolvedClasses_div_totient (IsSignModulus.predictionModulus K)

private theorem card_reducedClasses_false (L : ℕ) : #(reducedClasses L fun _ ↦ False) = 0 := by
  simp [reducedClasses]

private theorem predictsSquares_mod {N K x : ℕ} (hNK : N ≤ K) :
    PredictsSquares N (x % predictionModulus K) ↔ PredictsSquares N (x % predictionModulus N) := by
  have hQ := IsSignModulus.predictionModulus K
  have hQN := IsSignModulus.predictionModulus N
  refine forall₂_congr fun k hk ↦ ?_
  rw [classSign_mod hQ.eight_dvd fun k' hk' ↦ hQ.oddPrime_dvd k' (by omega),
    classSign_mod hQN.eight_dvd fun k' hk' ↦ hQN.oddPrime_dvd k' (by omega)]

private theorem firstMissingRule_mod {N K x : ℕ} (hNK : N ≤ K) :
    firstMissingRule N (x % predictionModulus K) ↔
      firstMissingRule N (x % predictionModulus N) := by
  have hQ := IsSignModulus.predictionModulus K
  have hQN := IsSignModulus.predictionModulus N
  refine firstMissingRule_congr fun k hk ↦ ?_
  rw [classSign_mod hQ.eight_dvd fun k' hk' ↦ hQ.oddPrime_dvd k' (by omega),
    classSign_mod hQN.eight_dvd fun k' hk' ↦ hQN.oddPrime_dvd k' (by omega)]

/-- The rule answering yes on the classes not resolved by `r₁, …, r_N`, and correctly elsewhere,
analysed at levels `K` and `N`. -/
theorem lateCount_false_add {N K : ℕ} (hNK : N ≤ K) :
    ((lateCount N K False : ℝ) + unresolvedCount K * (1 - binaryTail rokickiDigit K)) /
        (predictionModulus K).totient =
      (1 / 2) ^ (N + 1) * (1 - binaryTail rokickiDigit N) := by
  set Q := predictionModulus K
  set QN := predictionModulus N
  set G : ℕ → Prop := fun c ↦ PredictsSquares N c ∨ firstMissingRule N c
  have h := class_formula_eq (N := N) (IsSignModulus.predictionModulus K) G fun x ↦ by
    change PredictsSquares N _ ∨ _ ↔ PredictsSquares N _ ∨ _
    rw [predictsSquares_mod hNK, firstMissingRule_mod hNK]
  have e₁ : #(resolvedWrongClasses Q K fun c ↦ G (c % Q)) = lateCount N K False := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ ¬PredictsSquares K c ∧
      ((PredictsSquares N (c % Q) ∨ firstMissingRule N (c % Q)) ↔ ¬firstMissingRule K c) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    by_cases hN : PredictsSquares N c
    · simp only [hN, true_or, true_iff, iff_false, true_and]
    · rw [firstMissingRule_iff_of_not_forall hNK hN]
      simp only [hN, false_or, false_and, and_false, iff_false]
      intro ⟨_, _, h⟩
      by_cases hf : firstMissingRule K c
      · exact h.mp hf hf
      · exact hf (h.mpr hf)
  have e₂ : #(unresolvedYesClasses Q K fun c ↦ G (c % Q)) = unresolvedCount K := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares K c ∧
      (PredictsSquares N (c % Q) ∨ firstMissingRule N (c % Q)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Or.inl (h.2.mono hNK)⟩⟩
  have e₃ : #(unresolvedNoClasses Q K fun c ↦ G (c % Q)) = 0 := by
    rw [← card_reducedClasses_false Q]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares K c ∧
      ¬(PredictsSquares N (c % Q) ∨ firstMissingRule N (c % Q)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact iff_false_intro fun h ↦ h.2.2 (Or.inl (h.2.1.mono hNK))
  have e₄ : #(resolvedWrongClasses QN N fun c ↦ G (c % QN)) = 0 := by
    rw [← card_reducedClasses_false QN]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ ¬PredictsSquares N c ∧
      ((PredictsSquares N (c % QN) ∨ firstMissingRule N (c % QN)) ↔ ¬firstMissingRule N c) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    refine iff_false_intro fun ⟨_, hN, h⟩ ↦ ?_
    by_cases hf : firstMissingRule N c
    · exact h.mp (Or.inr hf) hf
    · exact hf ((h.mpr hf).resolve_left hN)
  have e₅ : #(unresolvedYesClasses QN N fun c ↦ G (c % QN)) = unresolvedCount N := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares N c ∧
      (PredictsSquares N (c % QN) ∨ firstMissingRule N (c % QN)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Or.inl h.2⟩⟩
  have e₆ : #(unresolvedNoClasses QN N fun c ↦ G (c % QN)) = 0 := by
    rw [← card_reducedClasses_false QN]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares N c ∧
      ¬(PredictsSquares N (c % QN) ∨ firstMissingRule N (c % QN)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact iff_false_intro fun h ↦ h.2.2 (Or.inl h.2.1)
  rw [e₁, e₂, e₃, e₄, e₅, e₆] at h
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at h
  refine h.trans ?_
  rw [← unresolvedCount_div_totient N]
  ring

/-- The rule answering yes on the classes resolved by `r₁, …, r_N` where `firstMissingRule N`
does, and no elsewhere, analysed at levels `K` and `N`. -/
theorem lateCount_true_add {N K : ℕ} (hNK : N ≤ K) :
    ((lateCount N K True : ℝ) + unresolvedCount K * binaryTail rokickiDigit K) /
        (predictionModulus K).totient =
      (1 / 2) ^ (N + 1) * binaryTail rokickiDigit N := by
  set Q := predictionModulus K
  set QN := predictionModulus N
  set G : ℕ → Prop := fun c ↦ ¬PredictsSquares N c ∧ firstMissingRule N c
  have h := class_formula_eq (N := N) (IsSignModulus.predictionModulus K) G fun x ↦ by
    change ¬PredictsSquares N _ ∧ _ ↔ ¬PredictsSquares N _ ∧ _
    rw [predictsSquares_mod hNK, firstMissingRule_mod hNK]
  have e₁ : #(resolvedWrongClasses Q K fun c ↦ G (c % Q)) = lateCount N K True := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ ¬PredictsSquares K c ∧
      ((¬PredictsSquares N (c % Q) ∧ firstMissingRule N (c % Q)) ↔ ¬firstMissingRule K c) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    by_cases hN : PredictsSquares N c
    · simp only [hN, not_true_eq_false, false_and, false_iff, not_not, iff_true, true_and]
    · rw [firstMissingRule_iff_of_not_forall hNK hN]
      simp only [hN, not_false_eq_true, true_and, false_and, and_false, iff_false]
      intro ⟨_, _, h⟩
      by_cases hf : firstMissingRule K c
      · exact h.mp hf hf
      · exact hf (h.mpr hf)
  have e₂ : #(unresolvedYesClasses Q K fun c ↦ G (c % Q)) = 0 := by
    rw [← card_reducedClasses_false Q]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares K c ∧
      (¬PredictsSquares N (c % Q) ∧ firstMissingRule N (c % Q)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact iff_false_intro fun h ↦ h.2.2.1 (h.2.1.mono hNK)
  have e₃ : #(unresolvedNoClasses Q K fun c ↦ G (c % Q)) = unresolvedCount K := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares K c ∧
      ¬(¬PredictsSquares N (c % Q) ∧ firstMissingRule N (c % Q)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun h' ↦ h'.1 (h.2.mono hNK)⟩⟩
  have e₄ : #(resolvedWrongClasses QN N fun c ↦ G (c % QN)) = 0 := by
    rw [← card_reducedClasses_false QN]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ ¬PredictsSquares N c ∧
      ((¬PredictsSquares N (c % QN) ∧ firstMissingRule N (c % QN)) ↔ ¬firstMissingRule N c) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    refine iff_false_intro fun ⟨_, hN, h⟩ ↦ ?_
    by_cases hf : firstMissingRule N c
    · exact h.mp ⟨hN, hf⟩ hf
    · exact hf (h.mpr hf).2
  have e₅ : #(unresolvedYesClasses QN N fun c ↦ G (c % QN)) = 0 := by
    rw [← card_reducedClasses_false QN]
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares N c ∧
      (¬PredictsSquares N (c % QN) ∧ firstMissingRule N (c % QN)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact iff_false_intro fun h ↦ h.2.2.1 h.2.1
  have e₆ : #(unresolvedNoClasses QN N fun c ↦ G (c % QN)) = unresolvedCount N := by
    refine congrArg card (reducedClasses_congr fun c hc ↦ ?_)
    change classSign c 0 ∧ PredictsSquares N c ∧
      ¬(¬PredictsSquares N (c % QN) ∧ firstMissingRule N (c % QN)) ↔ _
    rw [Nat.mod_eq_of_lt hc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun h' ↦ h'.1 h.2⟩⟩
  rw [e₁, e₂, e₃, e₄, e₅, e₆] at h
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at h
  refine h.trans ?_
  rw [← unresolvedCount_div_totient N]
  ring

/-- The classes resolved by `r₁, …, r_N` are a proportion `(1 - 2⁻ᴺ) / 2` of the reduced classes
modulo `Q_K`. -/
theorem resolvedCount_div_totient {N K : ℕ} (hNK : N ≤ K) :
    (resolvedCount N K : ℝ) / (predictionModulus K).totient = 1 / 2 - (1 / 2) ^ (N + 1) := by
  have hQ := IsSignModulus.predictionModulus K
  have p₁ := card_reducedClasses_add_card_reducedClasses (predictionModulus K)
    (P := fun c ↦ classSign c 0) (R := PredictsSquares N)
    (Q := fun c ↦ classSign c 0 ∧ PredictsSquares N c)
    (Q' := fun c ↦ classSign c 0 ∧ ¬PredictsSquares N c) (fun c ↦ Iff.rfl) (fun c ↦ Iff.rfl)
  have p₂ := card_reducedClasses_add_card_reducedClasses (predictionModulus K)
    (P := fun c ↦ classSign c 0 ∧ PredictsSquares N c) (R := PredictsSquares K)
    (Q := fun c ↦ classSign c 0 ∧ PredictsSquares K c)
    (Q' := fun c ↦ classSign c 0 ∧ PredictsSquares N c ∧ ¬PredictsSquares K c)
    (fun c ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.mono hNK⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩)
    (fun c ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩)
  have p₃ := card_reducedClasses_add_card_reducedClasses (predictionModulus K)
    (P := fun c ↦ classSign c 0 ∧ PredictsSquares N c ∧ ¬PredictsSquares K c)
    (R := firstMissingRule K)
    (Q := fun c ↦ classSign c 0 ∧ PredictsSquares N c ∧ ¬PredictsSquares K c ∧
      (firstMissingRule K c ↔ True))
    (Q' := fun c ↦ classSign c 0 ∧ PredictsSquares N c ∧ ¬PredictsSquares K c ∧
      (firstMissingRule K c ↔ False))
    (fun c ↦ by simp only [iff_true, and_assoc]) (fun c ↦ by simp only [iff_false, and_assoc])
  have hsum : (#(reducedClasses (predictionModulus K) fun c ↦ classSign c 0) : ℝ) =
      unresolvedCount K + lateCount N K True + lateCount N K False + resolvedCount N K := by
    unfold resolvedCount lateCount unresolvedCount
    rw [← p₁, ← p₂, ← p₃]
    push_cast
    ring
  have hφ : (0 : ℝ) < (predictionModulus K).totient := by
    exact_mod_cast Nat.totient_pos.mpr hQ.pos
  have hEl := card_eligibleClasses_div_totient hQ.eight_dvd hQ.pos
  have h₁ := lateCount_false_add hNK
  have h₂ := lateCount_true_add hNK
  rw [hsum] at hEl
  rw [div_eq_iff hφ.ne'] at hEl h₁ h₂ ⊢
  linear_combination hEl - h₁ - h₂

/-- The three counts of `hasPrimeDensity_wrong` for the lift rule, lift by lift. -/
theorem card_classes_liftRule {N d a b : ℕ} (hd : 0 < d) (ha : a ≤ d) (hb : b ≤ d) :
    #(resolvedWrongClasses (d * predictionModulus (liftLevel N d)) (liftLevel N d)
        fun c ↦ liftRule N d a b (c % (d * predictionModulus (liftLevel N d)))) =
      resolvedCount N (liftLevel N d) * a + lateCount N (liftLevel N d) False * b +
        lateCount N (liftLevel N d) True * (d - b) ∧
    #(unresolvedYesClasses (d * predictionModulus (liftLevel N d)) (liftLevel N d)
        fun c ↦ liftRule N d a b (c % (d * predictionModulus (liftLevel N d)))) =
      unresolvedCount (liftLevel N d) * b ∧
    #(unresolvedNoClasses (d * predictionModulus (liftLevel N d)) (liftLevel N d)
        fun c ↦ liftRule N d a b (c % (d * predictionModulus (liftLevel N d)))) =
      unresolvedCount (liftLevel N d) * (d - b) := by
  classical
  set K := liftLevel N d
  have hNK : N ≤ K := Nat.le_add_right N d
  set Q := predictionModulus K
  have hQ : IsSignModulus Q K := IsSignModulus.predictionModulus K
  have hrad : ∀ q, q.Prime → q ∣ d → q ∣ Q := fun q hq hqd ↦
    dvd_predictionModulus_liftLevel hd hq hqd
  -- The lift `γ + j Q` of `γ` predicts the same signs and has index `j`.
  have hsign (γ j : ℕ) (hγ : γ < Q) (i : ℕ) (hi : i ≤ K) :
      classSign (γ + j * Q) i ↔ classSign γ i :=
    classSign_add_mul hγ hQ.eight_dvd fun k hk ↦ hQ.oddPrime_dvd k (by omega)
  have hrule (γ j : ℕ) (hγ : γ < Q) (hj : j < d) :
      (liftRule N d a b ((γ + j * Q) % (d * Q)) ↔
        (PredictsSquares N γ ∧ j < b) ∨
          (¬PredictsSquares N γ ∧ (firstMissingRule N γ ↔ ¬j < a))) ∧
      (classSign (γ + j * Q) 0 ↔ classSign γ 0) ∧
      (PredictsSquares K (γ + j * Q) ↔ PredictsSquares K γ) ∧
      (firstMissingRule K (γ + j * Q) ↔ firstMissingRule K γ) := by
    have hlt : γ + j * Q < d * Q := by
      have : (j + 1) * Q ≤ d * Q := Nat.mul_le_mul_right Q hj
      nlinarith
    have hdiv : (γ + j * Q) / Q = j := by
      rw [Nat.add_mul_div_right _ _ hQ.pos, Nat.div_eq_of_lt hγ, zero_add]
    have huN : PredictsSquares N (γ + j * Q) ↔ PredictsSquares N γ :=
      forall₂_congr fun k hk ↦ hsign γ j hγ (k + 1) (by omega)
    have hfN : firstMissingRule N (γ + j * Q) ↔ firstMissingRule N γ :=
      firstMissingRule_congr fun k hk ↦ hsign γ j hγ (k + 1) (by omega)
    refine ⟨?_, hsign γ j hγ 0 (Nat.zero_le _),
      forall₂_congr fun k hk ↦ hsign γ j hγ (k + 1) (by omega),
      firstMissingRule_congr fun k hk ↦ hsign γ j hγ (k + 1) (by omega)⟩
    rw [Nat.mod_eq_of_lt hlt, liftRule]
    change (PredictsSquares N (γ + j * Q) ∧ (γ + j * Q) / Q < b) ∨
      (¬PredictsSquares N (γ + j * Q) ∧
        (firstMissingRule N (γ + j * Q) ↔ ¬(γ + j * Q) / Q < a)) ↔ _
    rw [huN, hfN, hdiv]
  set F : ℕ → Prop := fun c ↦ liftRule N d a b (c % (d * Q))
  have hPA (γ j : ℕ) (hγ : γ < Q) (hj : j < d) :
      (classSign (γ + j * Q) 0 ∧ ¬(∀ k < K, classSign (γ + j * Q) (k + 1)) ∧
        (F (γ + j * Q) ↔ ¬firstMissingRule K (γ + j * Q))) ↔
      classSign γ 0 ∧ ¬PredictsSquares K γ ∧
        (((PredictsSquares N γ ∧ j < b) ∨
          (¬PredictsSquares N γ ∧ (firstMissingRule N γ ↔ ¬j < a))) ↔
        ¬firstMissingRule K γ) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hrule γ j hγ hj
    change classSign _ 0 ∧ ¬PredictsSquares K _ ∧
      (liftRule N d a b ((γ + j * Q) % (d * Q)) ↔ _) ↔ _
    rw [h₁, h₂, h₃, h₄]
  have hPB (γ j : ℕ) (hγ : γ < Q) (hj : j < d) :
      (classSign (γ + j * Q) 0 ∧ (∀ k < K, classSign (γ + j * Q) (k + 1)) ∧
        F (γ + j * Q)) ↔ classSign γ 0 ∧ PredictsSquares K γ ∧ j < b := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hrule γ j hγ hj
    change classSign _ 0 ∧ PredictsSquares K _ ∧ liftRule N d a b ((γ + j * Q) % (d * Q)) ↔ _
    rw [h₁, h₂, h₃]
    constructor
    · rintro ⟨h₀, hK, (⟨-, h⟩ | ⟨hN, -⟩)⟩
      · exact ⟨h₀, hK, h⟩
      · exact absurd (hK.mono hNK) hN
    · rintro ⟨h₀, hK, h⟩
      exact ⟨h₀, hK, Or.inl ⟨hK.mono hNK, h⟩⟩
  have hPC (γ j : ℕ) (hγ : γ < Q) (hj : j < d) :
      (classSign (γ + j * Q) 0 ∧ (∀ k < K, classSign (γ + j * Q) (k + 1)) ∧
        ¬F (γ + j * Q)) ↔ classSign γ 0 ∧ PredictsSquares K γ ∧ ¬j < b := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hrule γ j hγ hj
    change classSign _ 0 ∧ PredictsSquares K _ ∧ ¬liftRule N d a b ((γ + j * Q) % (d * Q)) ↔ _
    rw [h₁, h₂, h₃]
    constructor
    · rintro ⟨h₀, hK, h⟩
      exact ⟨h₀, hK, fun h' ↦ h (Or.inl ⟨hK.mono hNK, h'⟩)⟩
    · rintro ⟨h₀, hK, h⟩
      refine ⟨h₀, hK, ?_⟩
      rintro (⟨-, h'⟩ | ⟨hN, -⟩)
      · exact h h'
      · exact hN (hK.mono hNK)
  refine ⟨?_, ?_, ?_⟩
  · rw [resolvedWrongClasses, card_reducedClasses_mul hQ.pos hrad, resolvedCount, lateCount,
      lateCount, ← sum_ite_reducedClasses_nat, ← sum_ite_reducedClasses_nat,
      ← sum_ite_reducedClasses_nat, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun γ hγm ↦ ?_
    have hγ : γ < Q := mem_range.mp (mem_filter.mp hγm).1
    by_cases h₀ : classSign γ 0
    swap
    · rw [card_filter_range_congr (q := fun _ ↦ False) fun j hj ↦
        iff_false_intro fun h ↦ h₀ ((hPA γ j hγ hj).mp h).1]
      simp [h₀]
    by_cases hN : PredictsSquares N γ
    · by_cases hK : PredictsSquares K γ
      · rw [card_filter_range_congr (q := fun _ ↦ False) fun j hj ↦
          iff_false_intro fun h ↦ ((hPA γ j hγ hj).mp h).2.1 hK]
        simp [h₀, hN, hK]
      · by_cases hf : firstMissingRule K γ
        · rw [card_filter_range_congr (q := fun j ↦ ¬j < b) fun j hj ↦ by
            rw [hPA γ j hγ hj]
            simp only [h₀, hN, hK, hf, true_and, not_true_eq_false, false_and, or_false,
              not_false_eq_true, iff_false]]
          simp only [h₀, hN, hK, hf, not_true_eq_false, and_false, and_self,
            not_false_eq_true, ↓reduceIte, zero_add, iff_false]
          exact card_filter_not_lt hb
        · rw [card_filter_range_congr (q := fun j ↦ j < b) fun j hj ↦ by
            rw [hPA γ j hγ hj]
            simp only [h₀, hN, hK, hf, true_and, not_true_eq_false, false_and, or_false,
              not_false_eq_true, iff_true]]
          simp only [h₀, hN, hK, hf, not_true_eq_false, and_false, and_self,
            not_false_eq_true, ↓reduceIte, zero_add, add_zero, iff_true]
          exact card_filter_lt hb
    · have hK : ¬PredictsSquares K γ := fun h ↦ hN (h.mono hNK)
      have hf := firstMissingRule_iff_of_not_forall hNK hN
      rw [card_filter_range_congr (q := fun j ↦ j < a) fun j hj ↦ by
        rw [hPA γ j hγ hj, hf]
        simp only [h₀, hN, hK, true_and, false_and, false_or, not_false_eq_true]
        tauto]
      simp only [h₀, hN, hK, not_false_eq_true, and_self, false_and, ↓reduceIte]
      exact card_filter_lt ha
  · rw [unresolvedYesClasses, card_reducedClasses_mul hQ.pos hrad, unresolvedCount,
      ← sum_ite_reducedClasses_nat]
    refine sum_congr rfl fun γ hγm ↦ ?_
    have hγ : γ < Q := mem_range.mp (mem_filter.mp hγm).1
    by_cases h : classSign γ 0 ∧ PredictsSquares K γ
    · rw [card_filter_range_congr (q := fun j ↦ j < b) fun j hj ↦ by
        rw [hPB γ j hγ hj]
        exact ⟨fun h' ↦ h'.2.2, fun h' ↦ ⟨h.1, h.2, h'⟩⟩]
      simp only [h, and_self, ↓reduceIte]
      exact card_filter_lt hb
    · rw [card_filter_range_congr (q := fun _ ↦ False) fun j hj ↦ by
        rw [hPB γ j hγ hj]
        exact iff_false_intro fun h' ↦ h ⟨h'.1, h'.2.1⟩]
      simp [h]
  · rw [unresolvedNoClasses, card_reducedClasses_mul hQ.pos hrad, unresolvedCount,
      ← sum_ite_reducedClasses_nat]
    refine sum_congr rfl fun γ hγm ↦ ?_
    have hγ : γ < Q := mem_range.mp (mem_filter.mp hγm).1
    by_cases h : classSign γ 0 ∧ PredictsSquares K γ
    · rw [card_filter_range_congr (q := fun j ↦ ¬j < b) fun j hj ↦ by
        rw [hPC γ j hγ hj]
        exact ⟨fun h' ↦ h'.2.2, fun h' ↦ ⟨h.1, h.2, h'⟩⟩]
      simp only [h, and_self, ↓reduceIte]
      exact card_filter_not_lt hb
    · rw [card_filter_range_congr (q := fun _ ↦ False) fun j hj ↦ by
        rw [hPC γ j hγ hj]
        exact iff_false_intro fun h' ↦ h ⟨h'.1, h'.2.1⟩]
      simp [h]

/-- **The lift rule realizes every rational mixture.** Observing `P` modulo `d Q_(N+d)`, the rule
`liftRule N d a b` has limiting error `mixedError N (a / d) (b / d)`. -/
theorem liftRealizes_proof : liftRealizes := by
  intro N d a b hd ha hb
  set K := liftLevel N d
  have hNK : N ≤ K := Nat.le_add_right N d
  set Q := predictionModulus K
  have hQ : IsSignModulus Q K := IsSignModulus.predictionModulus K
  have hrad : ∀ q, q.Prime → q ∣ d → q ∣ Q := fun q hq hqd ↦
    dvd_predictionModulus_liftLevel hd hq hqd
  have hL : IsSignModulus (d * Q) K := IsSignModulus.mul_predictionModulus hd (Nat.le_add_left d N)
  have hlim := tendsto_modulusDisagreement_of_isSignModulus hL dvd_rfl (liftRule N d a b)
  obtain ⟨hA, hB, hC⟩ := card_classes_liftRule (N := N) hd ha hb
  rw [hA, hB, hC, totient_mul_of_prime_dvd hQ.pos hrad] at hlim
  change Tendsto (modulusDisagreement (d * Q) (liftRule N d a b)) atTop _
  convert hlim using 2
  have hφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set w : ℝ := (1 / 2) ^ (N + 1)
  set E := binaryTail rokickiDigit K
  set E' := binaryTail rokickiDigit N
  have hX₀ : (lateCount N K False : ℝ) + unresolvedCount K * (1 - E) =
      w * (1 - E') * Q.totient := by
    rw [← div_eq_iff hφ.ne', lateCount_false_add hNK]
  have hX₁ : (lateCount N K True : ℝ) + unresolvedCount K * E = w * E' * Q.totient := by
    rw [← div_eq_iff hφ.ne', lateCount_true_add hNK]
  have hRN : (resolvedCount N K : ℝ) = (1 / 2 - w) * Q.totient := by
    rw [← div_eq_iff hφ.ne', resolvedCount_div_totient hNK]
  have hnum : (resolvedCount N K : ℝ) * a + lateCount N K False * b +
      lateCount N K True * (d - b) + unresolvedCount K * b * (1 - E) +
      unresolvedCount K * (d - b) * E =
      Q.totient * (a * (1 / 2 - w) + b * w * (1 - E') + (d - b) * w * E') := by
    linear_combination a * hRN + b * hX₀ + (d - b) * hX₁
  simp only [mixedError]
  push_cast [Nat.cast_sub hb]
  rw [show ((1 : ℝ) / 2) ^ N = 2 * w by simp only [w, pow_succ]; ring]
  rw [show (resolvedCount N K : ℝ) * a + lateCount N K False * b +
      lateCount N K True * (d - b) + unresolvedCount K * b * (1 - E) +
      unresolvedCount K * (d - b) * E = _ from hnum]
  field_simp
  ring

/-- A rational in `[0, 1]` is a fraction `a / d` of naturals with `0 < d` and `a ≤ d`. -/
theorem exists_eq_natCast_div {s : ℚ} (hs : s ∈ Set.Icc 0 1) :
    ∃ a d : ℕ, 0 < d ∧ a ≤ d ∧ s = (a : ℚ) / d := by
  refine ⟨s.num.toNat, s.den, s.den_pos, ?_, ?_⟩
  · have h₁ := Rat.num_le_denom_iff.mpr hs.2
    omega
  · have h : ((s.num.toNat : ℕ) : ℚ) = s.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs.1)]
    rw [h, Rat.num_div_den]

/-- **Sufficiency.** Every admissible value is the limiting error of a deterministic congruence
rule. -/
theorem errorSufficiency_proof : errorSufficiency := by
  intro v hv
  obtain ⟨N, s, t, hs, ht, rfl⟩ := (mixtureRange_proof v).mpr hv
  obtain ⟨a, d, hd, ha, rfl⟩ := exists_eq_natCast_div hs
  obtain ⟨b, d', hd', hb, rfl⟩ := exists_eq_natCast_div ht
  have hdd : 0 < d * d' := Nat.mul_pos hd hd'
  refine ⟨d * d' * predictionModulus (liftLevel N (d * d')),
    Nat.mul_pos hdd (predictionModulus_pos _), liftRule N (d * d') (a * d') (b * d), ?_⟩
  have h := liftRealizes_proof N (d * d') (a * d') (b * d) hdd (Nat.mul_le_mul_right d' ha)
    (by rw [mul_comm d d']; exact Nat.mul_le_mul_right d hb)
  convert h using 3 <;> push_cast <;> field_simp

end Realization

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.liftRealizes_proof
#print axioms RokickiConstant.PNT.ModulusTargets.errorSufficiency_proof
