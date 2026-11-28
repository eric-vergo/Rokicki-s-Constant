/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.AdaptiveSquareCharacter
import research.AdaptiveParity

/-! # Uniformity of eligible reduced classes for a finite adaptive tree -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.PNT.AdaptivePrediction

/-- All labels reachable on some branch, including unused branches for a particular modulus. -/
def Tree.labels {Q : Type*} [DecidableEq Q] : {n : ℕ} → Tree Q n → Finset Q
  | _, .leaf _ => ∅
  | _, .query q yes no => insert q (yes.labels ∪ no.labels)

theorem Tree.run_congr {Q : Type*} [DecidableEq Q] {n : ℕ} (t : Tree Q n) {f g : Q → Bool}
    (h : ∀ q ∈ t.labels, f q = g q) : t.run f = t.run g := by
  induction t with
  | leaf => rfl
  | query q yes no hy hn =>
    simp only [Tree.run,h q (by simp [Tree.labels])]
    rw [hy (fun q hq ↦ h q (by simp [Tree.labels,hq])), hn (fun q hq ↦ h q (by simp [Tree.labels,hq]))]

private theorem eligible_iff {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    (2 < p ∧ 2 < leastNonresidue p) ↔ jacobiSym 2 p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hg : (2:ℤ).gcd p = 1 := (hp.odd_of_ne_two (by omega)).coprime_two_left
  have hl := two_le_leastNonresidue (p := p) (by omega)
  have hsq : 2 < leastNonresidue p ↔ IsSquare (2 : ZMod p) := by
    constructor
    · intro h; exact_mod_cast isSquare_of_lt_leastNonresidue (by decide : 0 < 2) h
    · intro h
      by_contra! H
      have he := le_antisymm H hl
      have hns := not_isSquare_leastNonresidue (p := p) (by omega)
      rw [he] at hns
      exact hns (by exact_mod_cast h)
  rw [and_iff_right hp₂,hsq]
  rcases jacobiSym.eq_one_or_neg_one hg with h | h
  · simpa [h] using ZMod.isSquare_of_jacobiSym_eq_one h
  · simpa [h] using ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp h

private theorem density_classes {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (u : ι ↪ (ZMod M)ˣ) (S : Finset ι) :
    HasPrimeDensity (fun p ↦ ∃ x ∈ S, p%M=(u x : ZMod M).val) ((S.card:ℝ)/M.totient) := by
  have hh := HasPrimeDensity.sum (P := fun p ↦ ∃ x ∈ S, p%M=(u x : ZMod M).val)
    (Q := fun x p ↦ p%M=(u x : ZMod M).val) S
    (fun j _ ↦ hasPrimeDensity_mod (NeZero.pos M) (ZMod.val_coe_unit_coprime _) (ZMod.val_lt _))
    (fun p _ j _ k _ hj hk ↦ u.injective (Units.ext (ZMod.val_injective _ (hj.symm.trans hk))))
    (fun _ _ ↦ Iff.rfl)
  simpa [div_eq_mul_inv] using hh

/-- A single modulus on which the signs of all rational queries are determined. -/
noncomputable def treeModulus {n : ℕ} (t : Tree ℚˣ n) : ℕ :=
  8 * ∏ q ∈ t.labels, (4 * (rationalLabel q).natAbs)

theorem treeModulus_pos {n : ℕ} (t : Tree ℚˣ n) : 0 < treeModulus t := by
  apply Nat.mul_pos (by decide)
  exact prod_pos fun q _ ↦ Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (rationalLabel_ne_zero q))

theorem label_dvd_treeModulus {n : ℕ} (t : Tree ℚˣ n) {q : ℚˣ} (hq : q ∈ t.labels) :
    4*(rationalLabel q).natAbs ∣ treeModulus t :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) 8

private theorem queryCharacter_prime {M p : ℕ} [NeZero M] (a : ℤ) (h₈ : 8 ∣ M)
    (ha : 4*a.natAbs ∣ M) (_hp : p.Prime) (hcop : p.Coprime M) :
    queryCharacter a M h₈ ha (ZMod.unitOfCoprime p hcop) = jacobiSym a p := by
  have h₂ : 2 ∣ M := dvd_trans (by decide : 2 ∣ 8) h₈
  change jacobiSym a (ZMod.unitOfCoprime p hcop : ZMod M).val = _
  rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,jacobiSym.mod_right a
    ((hcop.of_dvd_right h₂).odd_of_right.mod_even (even_iff_two_dvd.mpr h₂)),
    Nat.mod_mod_of_dvd _ ha,← jacobiSym.mod_right a (hcop.of_dvd_right h₂).odd_of_right]

/-- Every adaptive rational decision tree accepts a dyadic proportion of the eligible primes. -/
theorem exists_dyadic_acceptance {n : ℕ} (t : Tree ℚˣ n) : ∃ z : ℤ,
    Tendsto (fun X ↦ (primeCount (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
        t.run (fun q ↦ rationalSquare q p) = true) X : ℝ) /
      primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop (𝓝 ((z:ℝ)/2^n)) := by
  classical
  let M := treeModulus t
  let : NeZero M := ⟨(treeModulus_pos t).ne'⟩
  have h₈ : 8 ∣ M := dvd_mul_right _ _
  have hM := Nat.le_of_dvd (NeZero.pos M) h₈
  let σ := queryCharacter 2 M h₈ (by exact h₈)
  let H := σ.ker
  let emb : H ↪ (ZMod M)ˣ := ⟨Subtype.val,Subtype.val_injective⟩
  let χ (q : ℚˣ) : H →* ℤ := if h : q ∈ t.labels then
    (queryCharacter (rationalLabel q) M h₈ (label_dvd_treeModulus t h)).comp H.subtype else 1
  let ok (x : H) := t.run (fun q ↦ decide (χ q x=1))
  let S := univ.filter (fun x : H ↦ ok x = true)
  have density (f : ℕ → Prop) (P : Finset H)
      (hmatch : ∀ p, p.Prime → M < p → (f p ↔ ∃ x ∈ P, p%M=(emb x : ZMod M).val)) :
      HasPrimeDensity f ((P.card:ℝ)/M.totient) := by
    apply (density_classes emb P).congr_finite (range (M+1))
    intro p hp hout
    exact (hmatch p hp (by simpa using hout)).symm
  have match' (p : ℕ) (hp : p.Prime) (hpM : M < p) :
      (2 < p ∧ 2 < leastNonresidue p ↔ ∃ x : H, p%M=(emb x : ZMod M).val) ∧
      (∀ x : H, p%M=(emb x : ZMod M).val → t.run (fun q ↦ rationalSquare q p) = ok x) := by
    have hc : p.Coprime M := hp.coprime_iff_not_dvd.mpr (fun hd ↦
      (not_le_of_gt hpM) (Nat.le_of_dvd (NeZero.pos M) hd))
    let u := ZMod.unitOfCoprime p hc
    have hu : (u : ZMod M).val = p%M := by simp [u,ZMod.val_natCast]
    have hu' (x : H) (hx : p%M=(emb x : ZMod M).val) : u=x.val :=
      Units.ext (ZMod.val_injective _ (hu.trans hx))
    have hz : σ u = jacobiSym 2 p := queryCharacter_prime _ _ _ hp hc
    constructor
    · rw [eligible_iff hp (by omega),←hz]
      constructor
      · intro h
        exact ⟨⟨u,h⟩,hu.symm⟩
      · rintro ⟨x,hx⟩
        rw [hu' x hx]
        exact x.property
    · intro x hx
      apply t.run_congr
      intro q hq
      have hqM := label_dvd_treeModulus t hq
      have hcop := hc.of_dvd_right (dvd_trans (dvd_mul_left _ 4) hqM)
      have hχ : χ q x = jacobiSym (rationalLabel q) p := by
        simp only [χ,dite_eq_left hq,MonoidHom.comp_apply,Subgroup.subtype_apply,←hu' x hx]
        exact queryCharacter_prime _ _ _ hp hc
      rw [hχ]
      exact Bool.eq_iff_iff.mpr (by simpa using rationalSquare_iff hp hcop)
  have hpop := density (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) univ (fun p hp hpM ↦ by
    simpa using (match' p hp hpM).1)
  have hacc := density (fun p ↦ (2 < p ∧ 2 < leastNonresidue p) ∧
      t.run (fun q ↦ rationalSquare q p)=true) S (fun p hp hpM ↦ by
    obtain ⟨hpop,hacc⟩ := match' p hp hpM
    rw [hpop]
    constructor
    · rintro ⟨⟨x,hx⟩,ht⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hacc x hx).symm.trans ht⟩,hx⟩
    · rintro ⟨x,hx,hp⟩
      exact ⟨⟨x,hp⟩,(hacc x hp).trans (mem_filter.mp hx).2⟩)
  obtain ⟨z,hz⟩ := integer_twistedAcceptance χ t 1
  have hcard : (2:ℤ)^n * S.card = z*Fintype.card H := by
    change 2^n * (∑ x : H, if ok x = true then (1:ℤ) else 0) = _ at hz
    rw [← sum_filter] at hz
    simpa only [sum_const,nsmul_eq_mul,mul_one] using hz
  have hH : (0:ℝ)<Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hφ : (0:ℝ)<M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hH' : (0:ℝ)<(univ : Finset H).card := by simpa using hH
  refine ⟨z, ?_⟩
  convert hacc.tendsto_div hpop (div_pos hH' hφ).ne' using 2
  simp only [card_univ]
  have hreal : (2:ℝ)^n * S.card = z*Fintype.card H := by exact_mod_cast hcard
  field_simp
  nlinarith

end RokickiConstant.PNT.AdaptivePrediction
