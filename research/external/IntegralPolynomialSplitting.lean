/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

import ErdosProblems.Erdos980.NaturalChebotarev.SplitTransfer.Algebra
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Complete splitting and reduction of a monic integral polynomial

Adapted from the Apache-2.0 proof in plby/lean-proofs, Erdos980/GoodPrimeBridge.lean,
at revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. This version replaces the
uniform prime-radical polynomial with any monic integral polynomial. The original
Frobenius argument and its finite collision exceptions are due to OpenAI Codex.
Adaptation by Eric Vergo and OpenAI Codex. -/

namespace RokickiConstant.IntegralSplitting

noncomputable section

open Polynomial NumberField Chebotarev Erdos980.NaturalChebotarev

abbrev rationalModel (f : ℤ[X]) := f.map (Int.castRingHom ℚ)
abbrev FieldOf (f : ℤ[X]) := (rationalModel f).SplittingField
abbrev reduction (p : ℕ) (f : ℤ[X]) := f.map (Int.castRingHom (ZMod p))

instance (f : ℤ[X]) : NumberField (FieldOf f) := NumberField.of_module_finite ℚ _
instance (f : ℤ[X]) : IsGalois ℚ (FieldOf f) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, Polynomial.SplittingField.instNormal _⟩

abbrev DefiningRoot (f : ℤ[X]) :=
  {x : FieldOf f // x ∈ (rationalModel f).rootSet (FieldOf f)}

variable {f : ℤ[X]}

private theorem reduction_def (p : ℕ) (f : ℤ[X]) :
    f.map (Int.castRingHom (ZMod p)) = reduction p f := rfl

private theorem integral_map_field :
    f.map (algebraMap ℤ (FieldOf f)) = (rationalModel f).map (algebraMap ℚ (FieldOf f)) := by
  change f.map (algebraMap ℤ (FieldOf f)) = (f.map (Int.castRingHom ℚ)).map _
  rw [Polynomial.map_map]
  congr 1

/-- Every defining root is an algebraic integer. -/
theorem root_isIntegral (hf : f.Monic) (x : DefiningRoot f) :
    IsIntegral ℤ (x.1 : FieldOf f) := by
  refine ⟨f,
    hf, ?_⟩
  have hx := (Polynomial.mem_rootSet.mp x.2).2
  rw [eval₂_eq_eval_map, integral_map_field]
  rw [aeval_def, eval₂_eq_eval_map] at hx
  exact hx

/-- A defining root regarded as an element of the full ring of integers. -/
def rootInteger (hf : f.Monic) (x : DefiningRoot f) : 𝓞 (FieldOf f) :=
  ⟨x.1, root_isIntegral hf x⟩

@[simp]
theorem rootInteger_coe (hf : f.Monic) (x : DefiningRoot f) :
    (rootInteger hf x : FieldOf f) = x.1 := rfl

theorem aeval_rootInteger_eq_zero (hf : f.Monic) (x : DefiningRoot f) :
    (aeval (rootInteger hf x) (f) :
      𝓞 (FieldOf f)) = 0 := by
  apply RingOfIntegers.coe_injective
  have hx := (Polynomial.mem_rootSet.mp x.2).2
  rw [aeval_def, Polynomial.hom_eval₂, map_zero]
  change eval₂ (algebraMap ℤ (FieldOf f)) x.1
    (f) = 0
  rw [eval₂_eq_eval_map, integral_map_field]
  rw [aeval_def, eval₂_eq_eval_map] at hx
  exact hx

/-- The integral defining polynomial already splits over the full ring of
integers of its splitting field. -/
theorem splits_ringOfIntegers (hf : f.Monic) :
    ((f).map
      (algebraMap ℤ (𝓞 (FieldOf f)))).Splits := by
  classical
  let g := (f).map
    (algebraMap ℤ (𝓞 (FieldOf f)))
  have hmap : g.map (algebraMap (𝓞 (FieldOf f))
      (FieldOf f)) =
      (rationalModel f).map
        (algebraMap ℚ (FieldOf f)) := by
    calc
      g.map (algebraMap (𝓞 (FieldOf f))
          (FieldOf f)) =
          (f).map
            (algebraMap ℤ (FieldOf f)) := by
        dsimp only [g]
        rw [Polynomial.map_map]
        congr 1
      _ = _ := integral_map_field
  apply Polynomial.Splits.of_splits_map_of_injective
    (i := algebraMap (𝓞 (FieldOf f)) (FieldOf f))
    RingOfIntegers.coe_injective
  · rw [hmap]
    exact Polynomial.SplittingField.splits (rationalModel f)
  · intro a ha
    rw [hmap] at ha
    let x : DefiningRoot f := ⟨a, Multiset.mem_toFinset.mpr ha⟩
    exact ⟨⟨a, root_isIntegral hf x⟩, rfl⟩

/-- A nonidentity automorphism moves at least one defining root. -/
theorem exists_root_moved (σ : Gal(FieldOf f/ℚ)) (hσ : σ ≠ 1) :
    ∃ x : DefiningRoot f, σ x.1 ≠ x.1 := by
  by_contra! hfix
  apply hσ
  have heq : σ.toAlgHom = AlgHom.id ℚ (FieldOf f) :=
    AlgHom.ext_of_adjoin_eq_top
    (Polynomial.SplittingField.adjoin_rootSet (rationalModel f))
    (fun x hx ↦ hfix ⟨x, hx⟩)
  apply AlgEquiv.ext
  exact fun x ↦ DFunLike.congr_fun heq x

/-- The integral difference between a root and one of its Galois conjugates. -/
def rootDifference (hf : f.Monic) (σ : Gal(FieldOf f/ℚ))
    (x : DefiningRoot f) : 𝓞 (FieldOf f) :=
  RingOfIntegers.mapRingEquiv σ.toRingEquiv (rootInteger hf x) - rootInteger hf x

theorem rootDifference_ne_zero_iff (hf : f.Monic)
    (σ : Gal(FieldOf f/ℚ)) (x : DefiningRoot f) :
    rootDifference hf σ x ≠ 0 ↔ σ x.1 ≠ x.1 := by
  have heq : rootDifference hf σ x = 0 ↔ σ x.1 = x.1 := by
    rw [rootDifference, sub_eq_zero, RingOfIntegers.ext_iff]
    rfl
  exact not_congr heq

/-- Prime ideals which identify a root with a genuinely different Galois
conjugate after reduction. -/
def CollisionIdeals (hf : f.Monic) (σ : Gal(FieldOf f/ℚ))
    (x : DefiningRoot f) : Set (Ideal (𝓞 (FieldOf f))) :=
  {P | P.IsPrime ∧ P ≠ ⊥ ∧ rootDifference hf σ x ∈ P}

theorem collisionIdeals_finite (hf : f.Monic)
    (σ : Gal(FieldOf f/ℚ)) (x : DefiningRoot f)
    (hmove : σ x.1 ≠ x.1) : (CollisionIdeals hf σ x).Finite := by
  let d := rootDifference hf σ x
  have hd : d ≠ 0 := (rootDifference_ne_zero_iff hf σ x).2 hmove
  have hspan : Ideal.span ({d} : Set (𝓞 (FieldOf f))) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hd
  let T : Set (IsDedekindDomain.HeightOneSpectrum
      (𝓞 (FieldOf f))) :=
    {v | v.asIdeal ∣ Ideal.span ({d} : Set (𝓞 (FieldOf f)))}
  have hT : T.Finite := Ideal.finite_factors hspan
  apply Set.Finite.subset (hT.image fun v ↦ v.asIdeal)
  intro P hP
  have hPle : Ideal.span ({d} : Set (𝓞 (FieldOf f))) ≤ P := by
    rw [Ideal.span_le]
    intro y hy
    simpa [Set.mem_singleton_iff.mp hy] using hP.2.2
  let v : IsDedekindDomain.HeightOneSpectrum
      (𝓞 (FieldOf f)) :=
    ⟨P, hP.1, hP.2.1⟩
  refine ⟨v, ?_, rfl⟩
  exact (Ideal.dvd_iff_le).2 hPle

private instance finite_definingRoot : Finite (DefiningRoot f) := by
  exact (Polynomial.rootSet_finite (rationalModel f)
    (FieldOf f)).to_subtype

/-- The rational primes at which two distinct conjugates of a defining root
can collide. -/
def collisionPrimes (hf : f.Monic) : Set ℕ :=
  {p | ∃ (σ : Gal(FieldOf f/ℚ)) (x : DefiningRoot f),
    σ x.1 ≠ x.1 ∧ ∃ P ∈ CollisionIdeals hf σ x,
      SplitTransfer.primeBelow (FieldOf f) P = p}

theorem collisionPrimes_finite (hf : f.Monic) :
    (collisionPrimes (f := f) hf).Finite := by
  classical
  let S : Set ℕ := ⋃ (σ : Gal(FieldOf f/ℚ)),
    ⋃ (x : DefiningRoot f),
      if h : σ x.1 ≠ x.1 then
        SplitTransfer.primeBelow (FieldOf f) ''
          CollisionIdeals hf σ x
      else ∅
  have hS : S.Finite := by
    dsimp only [S]
    refine Set.Finite.iUnion Set.finite_univ ?_ ?_
    · intro σ _
      refine Set.Finite.iUnion Set.finite_univ ?_ ?_
      · intro x _
        split_ifs with h
        · exact (collisionIdeals_finite hf σ x h).image _
        · exact Set.finite_empty
      · intro x hx
        exact (hx (Set.mem_univ x)).elim
    · intro σ hσ
      exact (hσ (Set.mem_univ σ)).elim
  apply hS.subset
  rintro p ⟨σ, x, hmove, P, hP, rfl⟩
  simp only [S, Set.mem_iUnion]
  refine ⟨σ, x, ?_⟩
  rw [dif_pos hmove]
  exact ⟨P, hP, rfl⟩

/-- Rational primes ramified in the splitting field. -/
def ramifiedPrimes : Set ℕ :=
  {p | p.Prime ∧ ¬ UnramifiedIn ℚ (FieldOf f)
    (SplitTransfer.rationalIdeal p)}

theorem ramifiedPrimes_finite :
    (ramifiedPrimes (f := f)).Finite := by
  let T : Set (Ideal (𝓞 ℚ)) :=
    {P | P.IsPrime ∧ P ≠ ⊥ ∧ ¬ UnramifiedIn ℚ (FieldOf f) P}
  have hT : T.Finite := finite_ramifiedIn ℚ (FieldOf f)
  apply (hT.image Ideal.absNorm).subset
  rintro p ⟨hp, hram⟩
  let P := SplitTransfer.rationalIdeal p
  have hPprime : P.IsPrime :=
    SplitTransfer.rationalIdeal_isPrime hp
  have hP0 : P ≠ ⊥ := by
    intro h
    have hn := congrArg Ideal.absNorm h
    rw [SplitTransfer.absNorm_rationalIdeal,
      Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn
  refine ⟨P, ⟨hPprime, hP0, hram⟩, ?_⟩
  exact SplitTransfer.absNorm_rationalIdeal p

/-- The complete finite exceptional set used by the local/global splitting
bridge. -/
def badPrimes (hf : f.Monic) : Set ℕ :=
  collisionPrimes (f := f) hf ∪ ramifiedPrimes (f := f)

theorem badPrimes_finite (hf : f.Monic) :
    (badPrimes (f := f) hf).Finite :=
  (collisionPrimes_finite (f := f) hf).union
    (ramifiedPrimes_finite (f := f))

/-- If the reduced defining polynomial splits, every defining root is fixed
modulo a prime above `p` by an arithmetic Frobenius at that prime. -/
theorem rootDifference_mem_of_splits {p : ℕ} (hp : p.Prime)
    (hf : f.Monic)
    (P : Ideal (𝓞 (FieldOf f))) [hPprime : P.IsPrime]
    (hP0 : P ≠ ⊥)
    (hlo : P.LiesOver
      (SplitTransfer.rationalIdeal p))
    (σ : Gal(FieldOf f/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P)
    (hsplit : (reduction p f).Splits)
    (x : DefiningRoot f) : rootDifference hf σ x ∈ P := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : P.IsMaximal := hPprime.isMaximal hP0
  let : Field (𝓞 (FieldOf f) ⧸ P) := Ideal.Quotient.field P
  let : P.LiesOver
      (SplitTransfer.rationalIdeal p) := hlo
  have hp_mem_base :
      (p : 𝓞 ℚ) ∈ SplitTransfer.rationalIdeal p := by
    exact Ideal.subset_span (by simp)
  have hp_mem : (p : 𝓞 (FieldOf f)) ∈ P := by
    exact (Ideal.mem_of_liesOver (P := P)
      (p := SplitTransfer.rationalIdeal p) (p : 𝓞 ℚ)).mp
      hp_mem_base
  have hp_zero : (p : 𝓞 (FieldOf f) ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  let : CharP (𝓞 (FieldOf f) ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 hp_zero
  let i : ZMod p →+* (𝓞 (FieldOf f) ⧸ P) :=
    ZMod.castHom dvd_rfl _
  have hi : Function.Injective i := i.injective
  let z := rootInteger hf x
  let y : 𝓞 (FieldOf f) ⧸ P := Ideal.Quotient.mk P z
  have hpoly :
      (reduction p f).map i =
        (f).map
          ((Ideal.Quotient.mk P).comp
            (algebraMap ℤ (𝓞 (FieldOf f)))) := by
    rw [← reduction_def p f,
      Polynomial.map_map]
    congr 1
    apply RingHom.ext_int
  have hyroot :
      y ∈ ((reduction p f).map i).roots := by
    have hz := congrArg (Ideal.Quotient.mk P)
      (aeval_rootInteger_eq_zero hf x)
    have heval :
        ((f).map
          ((Ideal.Quotient.mk P).comp
            (algebraMap ℤ (𝓞 (FieldOf f))))).eval y = 0 := by
      rw [aeval_def, Polynomial.hom_eval₂, map_zero] at hz
      change eval₂ ((Ideal.Quotient.mk P).comp
        (algebraMap ℤ (𝓞 (FieldOf f)))) y
        (f) = 0 at hz
      rw [eval₂_eq_eval_map] at hz
      exact hz
    rw [hpoly]
    rw [Polynomial.mem_roots]
    · exact heval
    · exact (hf.map _).ne_zero
  have hyrange : y ∈ Set.range i := by
    rw [hsplit.roots_map i] at hyroot
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hyroot
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hyrange
  have hypow : y ^ p = y := by
    rw [← ha, ← map_pow, ZMod.pow_card]
  have hcard :
      Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hlo.over.symm,
      SplitTransfer.absNorm_rationalIdeal]
  rw [← Ideal.Quotient.eq_zero_iff_mem, rootDifference, map_sub,
    sub_eq_zero]
  rw [show Ideal.Quotient.mk P
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv z) =
      y ^ Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) by
        exact hσ.mk_apply z]
  rw [hcard, hypow]

/-- Away from the finite bad set, splitting of the reduced defining
polynomial forces complete splitting of the rational prime in the Kummer
field. -/
theorem isCompletelySplit_of_splits_of_not_mem_bad {p : ℕ}
    (hp : p.Prime) (hf : f.Monic)
    (hgood : p ∉ badPrimes (f := f) hf)
    (hsplit : (reduction p f).Splits) :
    SplitTransfer.IsCompletelySplit
      (FieldOf f) p := by
  have hnotram : p ∉ ramifiedPrimes (f := f) :=
    fun h ↦ hgood (Or.inr h)
  have hunr : UnramifiedIn ℚ (FieldOf f)
      (SplitTransfer.rationalIdeal p) := by
    by_contra h
    exact hnotram ⟨hp, h⟩
  let : (SplitTransfer.rationalIdeal p).IsPrime :=
    SplitTransfer.rationalIdeal_isPrime hp
  obtain ⟨P, hPprime, hlo, hP0⟩ :=
    exists_prime_liesOver ℚ (FieldOf f)
      (SplitTransfer.rationalIdeal p) hunr.ne_bot
  let : P.IsPrime := hPprime
  let : Finite (𝓞 (FieldOf f) ⧸ P) :=
    hunr.finite_quotient ℚ (FieldOf f) P hlo
  let σ : Gal(FieldOf f/ℚ) :=
    arithFrobAt (𝓞 ℚ) Gal(FieldOf f/ℚ) P
  have hσfrob : IsArithFrobAt (𝓞 ℚ) σ P :=
    IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(FieldOf f/ℚ) P
  have hσone : σ = 1 := by
    by_contra hσ
    obtain ⟨x, hmove⟩ := exists_root_moved σ hσ
    have hmem : rootDifference hf σ x ∈ P :=
      rootDifference_mem_of_splits hp hf P hP0 hlo σ hσfrob hsplit x
    have hPcoll : P ∈ CollisionIdeals hf σ x :=
      ⟨hPprime, hP0, hmem⟩
    have hpbelow :
        SplitTransfer.primeBelow
          (FieldOf f) P = p := by
      rw [SplitTransfer.primeBelow, hlo.over.symm,
        SplitTransfer.absNorm_rationalIdeal]
    apply hgood
    apply Or.inl
    exact ⟨σ, x, hmove, P, hPcoll, hpbelow⟩
  refine ⟨hp, hunr, ?_⟩
  rw [frobeniusClass_eq_mk_of_isArithFrobAt ℚ (FieldOf f)
    (SplitTransfer.rationalIdeal p) hunr σ P hσfrob hlo,
    hσone]

/-- At a completely split rational prime, the reduction of the integral
defining polynomial splits over the prime field.  This direction has no
extra exceptional primes: residue degree one identifies every residue field
above `p` with `ZMod p`. -/
theorem reduction_splits_of_isCompletelySplit {p : ℕ}
    (hf : f.Monic)
    (hsplit : SplitTransfer.IsCompletelySplit
      (FieldOf f) p) :
    (reduction p f).Splits := by
  classical
  let : Fact p.Prime := ⟨hsplit.1⟩
  let : (SplitTransfer.rationalIdeal p).IsPrime :=
    SplitTransfer.rationalIdeal_isPrime hsplit.1
  obtain ⟨P, hPprime, hlo, hP0⟩ :=
    exists_prime_liesOver ℚ (FieldOf f)
      (SplitTransfer.rationalIdeal p)
      hsplit.2.1.ne_bot
  let : P.IsPrime := hPprime
  let : P.IsMaximal := hPprime.isMaximal hP0
  let : Field (𝓞 (FieldOf f) ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 (FieldOf f) ⧸ P) :=
    hsplit.2.1.finite_quotient ℚ (FieldOf f) P hlo
  let : P.LiesOver
      (SplitTransfer.rationalIdeal p) := hlo
  have hp_mem_base :
      (p : 𝓞 ℚ) ∈ SplitTransfer.rationalIdeal p := by
    exact Ideal.subset_span (by simp)
  have hp_mem : (p : 𝓞 (FieldOf f)) ∈ P := by
    exact (Ideal.mem_of_liesOver (P := P)
      (p := SplitTransfer.rationalIdeal p)
      (p : 𝓞 ℚ)).mp hp_mem_base
  have hp_zero : (p : 𝓞 (FieldOf f) ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  let : CharP (𝓞 (FieldOf f) ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hsplit.1).2 hp_zero
  let i : ZMod p →+* (𝓞 (FieldOf f) ⧸ P) :=
    ZMod.castHom dvd_rfl _
  have hdeg : SplitTransfer.residueDegree
      (FieldOf f) P = 1 :=
    SplitTransfer.residueDegree_eq_one_of_isCompletelySplit
      (FieldOf f) hsplit hPprime hP0 hlo
  have hpbelow : SplitTransfer.primeBelow
      (FieldOf f) P = p := by
    rw [SplitTransfer.primeBelow, hlo.over.symm,
      SplitTransfer.absNorm_rationalIdeal]
  have hcard : Nat.card (𝓞 (FieldOf f) ⧸ P) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      SplitTransfer.absNorm_eq_primeBelow_pow_residueDegree
        (FieldOf f) hPprime hP0,
      hpbelow, hdeg, pow_one]
  have hi_bij : Function.Bijective i :=
    (Nat.bijective_iff_injective_and_card i).2
      ⟨i.injective, by rw [Nat.card_zmod, hcard]⟩
  have hpoly :
      (reduction p f).map i =
        (f).map
          ((Ideal.Quotient.mk P).comp
            (algebraMap ℤ (𝓞 (FieldOf f)))) := by
    rw [← reduction_def p f,
      Polynomial.map_map]
    congr 1
    apply RingHom.ext_int
  have hmapped : ((reduction p f).map i).Splits := by
    rw [hpoly]
    have h := (splits_ringOfIntegers
      (f := f) hf).map (Ideal.Quotient.mk P)
    simpa only [Polynomial.map_map] using h
  exact Polynomial.Splits.of_splits_map_of_injective i.injective hmapped
    (fun a _ ↦ hi_bij.surjective a)

/-- The exact good-prime local/global bridge for a monic integral polynomial. -/
theorem isCompletelySplit_iff_reduction_splits
    {p : ℕ} (hp : p.Prime) (hf : f.Monic)
    (hgood : p ∉ badPrimes (f := f) hf) :
    SplitTransfer.IsCompletelySplit
        (FieldOf f) p ↔
      (reduction p f).Splits := by
  constructor
  · exact reduction_splits_of_isCompletelySplit hf
  · exact isCompletelySplit_of_splits_of_not_mem_bad hp hf hgood

/-- Set-finite packaging of the good-prime bridge, convenient for removing
the exceptional primes from counting functions. -/
theorem exists_finite_badPrimes_split_iff (hf : f.Monic) :
    ∃ S : Set ℕ, S.Finite ∧
      ∀ {p : ℕ}, p.Prime → p ∉ S →
        (SplitTransfer.IsCompletelySplit
            (FieldOf f) p ↔
          (reduction p f).Splits) := by
  exact ⟨badPrimes (f := f) hf, badPrimes_finite hf,
    fun hp hgood ↦
      isCompletelySplit_iff_reduction_splits hp hf hgood⟩

end
end RokickiConstant.IntegralSplitting
