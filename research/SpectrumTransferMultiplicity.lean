/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.SpectrumTransferTargets
import RokickiConstantPNT.ClassErrorLaw

/-!
# Errors and their multiplicities for the canonical moduli

For the modulus `Q_N = 8 r₁ ⋯ r_N` there are `H = φ(Q_N) / 2` eligible classes, of which
`U = H / 2ᴺ` are unresolved and `R = H - U` resolved. A rule answering yes exactly on a set `S`
of eligible classes is wrong on `j` resolved classes and answers yes on `k` unresolved ones. By
`hasPrimeDensity_wrong` its limiting error is `(j + k + (U - 2k)E) / H` with `E = {2ᴺρ}`
(`canonicalRate_proof`).

Since `E` is irrational, the pair `(j, k)` is determined by the error. The sets with given `(j, k)`
correspond to a choice of `j` resolved classes on which to be wrong and `k` unresolved classes on
which to answer yes, so there are `binom(R, j) binom(U, k)` of them
(`canonicalMultiplicity_proof`).
-/

open Filter Finset Real
open scoped Topology symmDiff
namespace RokickiConstant.PNT.ModulusTargets

theorem eligibleClasses_eq (N : ℕ) :
    eligibleClasses N = reducedClasses (predictionModulus N) fun c ↦ classSign c 0 := by
  ext c
  simp [eligibleClasses, reducedClasses]

theorem unresolvedClasses_eq (N : ℕ) :
    unresolvedClasses N = reducedClasses (predictionModulus N)
      fun c ↦ classSign c 0 ∧ ∀ k < N, classSign c (k + 1) := by
  ext c
  simp [unresolvedClasses, eligibleClasses, reducedClasses, and_assoc]

/-- Half of the reduced classes modulo `Q_N` are eligible. -/
theorem two_mul_card_eligibleClasses (N : ℕ) :
    2 * #(eligibleClasses N) = (predictionModulus N).totient := by
  have hQ := IsSignModulus.predictionModulus N
  have h := card_eligibleClasses_div_totient hQ.eight_dvd hQ.pos
  rw [← eligibleClasses_eq] at h
  have hφ : (0 : ℝ) < (predictionModulus N).totient := by
    exact_mod_cast Nat.totient_pos.mpr hQ.pos
  rw [div_eq_iff hφ.ne'] at h
  exact_mod_cast (by linarith : (2 * #(eligibleClasses N) : ℝ) = (predictionModulus N).totient)

/-- A proportion `2⁻ᴺ` of the eligible classes modulo `Q_N` are unresolved. -/
theorem two_pow_mul_card_unresolvedClasses (N : ℕ) :
    2 ^ N * #(unresolvedClasses N) = #(eligibleClasses N) := by
  have hQ := IsSignModulus.predictionModulus N
  have h := card_unresolvedClasses_div_totient hQ
  rw [← unresolvedClasses_eq] at h
  have hφ : (0 : ℝ) < (predictionModulus N).totient := by
    exact_mod_cast Nat.totient_pos.mpr hQ.pos
  rw [div_eq_iff hφ.ne'] at h
  have he : (2 * #(eligibleClasses N) : ℝ) = (predictionModulus N).totient := by
    exact_mod_cast two_mul_card_eligibleClasses N
  have : (2 : ℝ) ^ N * #(unresolvedClasses N) = #(eligibleClasses N) := by
    rw [h, pow_succ, one_div_pow, ← he]
    field_simp
  exact_mod_cast this

/-- The eligible classes split into the resolved and the unresolved ones. -/
theorem card_resolvedClasses_add (N : ℕ) :
    #(resolvedClasses N) + #(unresolvedClasses N) = #(eligibleClasses N) := by
  classical
  rw [add_comm, unresolvedClasses, resolvedClasses]
  exact card_filter_add_card_filter_not _

/-- Error formula for a set of residue classes, including sets containing ineligible classes. -/
theorem tendsto_disagreement_canonical (N : ℕ) (S : Finset ℕ) :
    Tendsto (disagreement (predictionModulus N) (· ∈ S)) atTop
      (𝓝 (canonicalError N (resolvedWrong N S) (unresolvedYes N S))) := by
  classical
  set Q := predictionModulus N
  have hQ := IsSignModulus.predictionModulus N
  have h := tendsto_modulusDisagreement_of_isSignModulus hQ dvd_rfl (· ∈ S)
  have hA : #(resolvedWrongClasses Q N fun c ↦ c % Q ∈ S) = resolvedWrong N S := by
    refine congrArg card (ext fun c ↦ ?_)
    simp only [resolvedWrongClasses, reducedClasses, resolvedClasses, eligibleClasses,
      mem_filter, mem_range]
    constructor
    · rintro ⟨hc, hcop, h₀, hu, hS⟩
      rw [Nat.mod_eq_of_lt hc] at hS
      exact ⟨⟨⟨hc, hcop, h₀⟩, hu⟩, hS⟩
    · rintro ⟨⟨⟨hc, hcop, h₀⟩, hu⟩, hS⟩
      rw [Nat.mod_eq_of_lt hc]
      exact ⟨hc, hcop, h₀, hu, hS⟩
  have hB : #(unresolvedYesClasses Q N fun c ↦ c % Q ∈ S) = unresolvedYes N S := by
    refine congrArg card (ext fun c ↦ ?_)
    simp only [unresolvedYesClasses, reducedClasses, unresolvedClasses, eligibleClasses,
      mem_inter, mem_filter, mem_range]
    constructor
    · rintro ⟨hc, hcop, h₀, hu, hS⟩
      rw [Nat.mod_eq_of_lt hc] at hS
      exact ⟨⟨⟨hc, hcop, h₀⟩, hu⟩, hS⟩
    · rintro ⟨⟨⟨hc, hcop, h₀⟩, hu⟩, hS⟩
      rw [Nat.mod_eq_of_lt hc]
      exact ⟨hc, hcop, h₀, hu, hS⟩
  have hBC := card_reducedClasses_add_card_reducedClasses Q
    (P := fun c ↦ classSign c 0 ∧ ∀ k < N, classSign c (k + 1)) (R := fun c ↦ c % Q ∈ S)
    (Q := fun c ↦ classSign c 0 ∧ (∀ k < N, classSign c (k + 1)) ∧ c % Q ∈ S)
    (Q' := fun c ↦ classSign c 0 ∧ (∀ k < N, classSign c (k + 1)) ∧ c % Q ∉ S)
    (fun c ↦ by rw [and_assoc]) (fun c ↦ by rw [and_assoc])
  rw [← unresolvedClasses_eq] at hBC
  change #(unresolvedYesClasses Q N _) + #(unresolvedNoClasses Q N _) = _ at hBC
  have hC : (#(unresolvedNoClasses Q N fun c ↦ c % Q ∈ S) : ℝ) =
      #(unresolvedClasses N) - unresolvedYes N S := by
    rw [← hBC, hB]
    push_cast
    ring
  rw [hA, hB, hC] at h
  have he : (#(eligibleClasses N) : ℝ) = Q.totient / 2 := by
    rw [← (by exact_mod_cast two_mul_card_eligibleClasses N :
      (2 * #(eligibleClasses N) : ℝ) = Q.totient)]
    ring
  convert h using 2
  · rfl
  · rw [canonicalError, he]
    field_simp
    ring

/-- Error formula and normalization for the eligible classes. -/
theorem canonicalRate_proof : canonicalRate := fun N ↦
  ⟨two_mul_card_eligibleClasses N, two_pow_mul_card_unresolvedClasses N,
    fun S _ ↦ tendsto_disagreement_canonical N S⟩

/-- The fractional part `{2ᴺρ}` is irrational. -/
theorem irrational_binaryTail_rokickiDigit (N : ℕ) : Irrational (binaryTail rokickiDigit N) := by
  rw [← two_pow_mul_rokickiConstant_sub_oeisA362583]
  have h := (Real.irrational_rokickiConstant'.sub_ratCast ((oeisA362583 N : ℚ) / 2 ^ N)).ratCast_mul
    (q := (2 : ℚ) ^ N) (by positivity)
  convert h using 1
  push_cast
  ring

/-- Distinct pairs `(j, k)` give distinct errors. -/
theorem canonicalError_inj {N j k j' k' : ℕ} :
    canonicalError N j' k' = canonicalError N j k ↔ j' = j ∧ k' = k := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  have hH : (0 : ℝ) < #(eligibleClasses N) := by
    have h₂ := two_mul_card_eligibleClasses N
    have : 0 < (predictionModulus N).totient := Nat.totient_pos.mpr (predictionModulus_pos N)
    exact_mod_cast (by omega : 0 < #(eligibleClasses N))
  unfold canonicalError at h
  rw [div_left_inj₀ hH.ne'] at h
  set E := binaryTail rokickiDigit N
  have hk : k' = k := by
    by_contra hne
    have hd : (2 * (k : ℝ) - 2 * k') ≠ 0 := by
      intro h0
      exact hne (by exact_mod_cast (by linarith : (k' : ℝ) = k))
    have hE : E = (((j + k : ℕ) : ℝ) - ((j' + k' : ℕ) : ℝ)) / (2 * k - 2 * k') := by
      push_cast
      rw [eq_div_iff hd]
      linarith
    refine (irrational_binaryTail_rokickiDigit N).ne_rat
      ((((j + k : ℕ) : ℚ) - ((j' + k' : ℕ) : ℚ)) / (2 * k - 2 * k')) ?_
    change E = _
    rw [hE]
    push_cast
    ring
  subst hk
  exact ⟨by exact_mod_cast (by linarith : (j' : ℝ) = j), rfl⟩

open Classical in
/-- The classes `S` of a rule with `j` wrong resolved classes and `k` unresolved yes answers are
in bijection with a choice of `j` resolved and `k` unresolved classes. -/
theorem card_filter_resolvedWrong_unresolvedYes (N j k : ℕ) :
    #{S ∈ (eligibleClasses N).powerset | resolvedWrong N S = j ∧ unresolvedYes N S = k} =
      (#(resolvedClasses N)).choose j * (#(unresolvedClasses N)).choose k := by
  set El := eligibleClasses N
  set Re := resolvedClasses N
  set Un := unresolvedClasses N
  set T := {c ∈ Re | firstMissingRule N c}
  have hcover (x : ℕ) : x ∈ El ↔ x ∈ Re ∨ x ∈ Un := by
    simp only [Re, Un, resolvedClasses, unresolvedClasses, mem_filter]
    tauto
  have hdisj (x : ℕ) (h : x ∈ Re) : x ∉ Un := by
    simp only [Re, Un, resolvedClasses, unresolvedClasses, mem_filter] at h ⊢
    exact fun h' ↦ h.2 h'.2
  have hT (x : ℕ) : x ∈ T ↔ x ∈ Re ∧ firstMissingRule N x := mem_filter
  have hwrong (S : Finset ℕ) : resolvedWrong N S = #((S ∩ Re) ∆ T) := by
    change #{c ∈ Re | c ∈ S ↔ ¬firstMissingRule N c} = _
    refine congrArg card (ext fun x ↦ ?_)
    rw [mem_filter, mem_symmDiff, mem_inter, hT]
    by_cases h₁ : x ∈ Re <;> by_cases h₂ : x ∈ S <;> by_cases h₃ : firstMissingRule N x <;>
      simp [h₁, h₂, h₃]
  rw [← card_powersetCard j Re, ← card_powersetCard k Un, ← card_product]
  refine card_nbij' (fun S ↦ ((S ∩ Re) ∆ T, Un ∩ S)) (fun x ↦ x.1 ∆ T ∪ x.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨fun x hx ↦ ?_, by rw [← hwrong, hS.2.1]⟩, inter_subset_left, hS.2.2⟩
    rcases mem_symmDiff.mp hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact (mem_inter.mp hx).2
    · exact ((hT x).mp hx).1
  · rintro ⟨B, C⟩ hx
    simp only [mem_coe, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hB, hBc⟩, hC, hCc⟩ := hx
    have hBT : B ∆ T ⊆ Re := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hx, -⟩ | ⟨hx, -⟩
      · exact hB hx
      · exact ((hT x).mp hx).1
    have hsplit : (B ∆ T ∪ C) ∩ Re = B ∆ T := by
      ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨h, hR⟩ ↦ h.resolve_right fun hx ↦ hdisj x hR (hC hx), fun h ↦ ⟨Or.inl h, hBT h⟩⟩
    have hsplit' : Un ∩ (B ∆ T ∪ C) = C := by
      ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hU, h⟩ ↦ h.resolve_left fun hx ↦ hdisj x (hBT hx) hU, fun h ↦ ⟨hC h, Or.inr h⟩⟩
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
    · rcases mem_union.mp hx with hx | hx
      · exact (hcover x).mpr (Or.inl (hBT hx))
      · exact (hcover x).mpr (Or.inr (hC hx))
    · rw [hwrong, hsplit, symmDiff_symmDiff_cancel_right, hBc]
    · rw [unresolvedYes, hsplit', hCc]
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
    change (S ∩ Re) ∆ T ∆ T ∪ Un ∩ S = S
    rw [symmDiff_symmDiff_cancel_right]
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      rcases (hcover x).mp (hS.1 h) with hR | hU
      · exact Or.inl ⟨h, hR⟩
      · exact Or.inr ⟨hU, h⟩
  · rintro ⟨B, C⟩ hx
    simp only [mem_coe, mem_product, mem_powersetCard] at hx
    obtain ⟨⟨hB, -⟩, hC, -⟩ := hx
    have hBT : B ∆ T ⊆ Re := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hx, -⟩ | ⟨hx, -⟩
      · exact hB hx
      · exact ((hT x).mp hx).1
    simp only [Prod.mk.injEq]
    constructor
    · have hsplit : (B ∆ T ∪ C) ∩ Re = B ∆ T := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hR⟩ ↦ h.resolve_right fun hx ↦ hdisj x hR (hC hx),
          fun h ↦ ⟨Or.inl h, hBT h⟩⟩
      rw [hsplit, symmDiff_symmDiff_cancel_right]
    · ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hU, h⟩ ↦ h.resolve_left fun hx ↦ hdisj x (hBT hx) hU, fun h ↦ ⟨hC h, Or.inr h⟩⟩

/-- **Multiplicities.** For `j ≤ R` and `k ≤ U`, exactly `binom(R, j) binom(U, k)` sets of
eligible classes modulo `Q_N` give the error `(j + k + (U - 2k)E) / H`. -/
theorem canonicalMultiplicity_proof : canonicalMultiplicity := by
  intro N j k _ _
  classical
  rw [← card_filter_resolvedWrong_unresolvedYes]
  congr 1
  exact filter_congr fun S _ ↦ canonicalError_inj

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.canonicalRate_proof
#print axioms RokickiConstant.PNT.ModulusTargets.canonicalMultiplicity_proof
