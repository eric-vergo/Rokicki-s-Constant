/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.external.SexticEligibleDegree

/-! # Independent sextic radical coordinates -/

open Finset Erdos240.Kummer Towers.CField.KTheory
namespace RokickiConstant.SexticNonresidue

local notation "K₆" => CyclotomicField 6 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₆) (by norm_num)

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {g : G} {n : ℕ}
    (hg : g ^ n = 1) (m : ℕ) : g ^ (m % n) = g ^ m := by
  calc
    g ^ (m % n) = g ^ ((m % n) % orderOf g) := (pow_mod_orderOf _ _).symm
    _ = g ^ (m % orderOf g) := by
      rw [Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hg)]
    _ = g ^ m := pow_mod_orderOf _ _

private noncomputable def cyclicHom {G : Type*} [Group G] (n : ℕ) [NeZero n]
    (g : G) (hg : g ^ n = 1) : Multiplicative (ZMod n) →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod n).val = 1; simp
  map_mul' x y := by
    change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add, pow_mod_of_pow_eq_one hg]

private theorem cyclicHom_one {G : Type*} [Group G] (n : ℕ) [NeZero n]
    (g : G) (hg : g ^ n = 1) : cyclicHom n g hg (Multiplicative.ofAdd 1) = g := by
  change g ^ (1 : ZMod n).val = g
  rw [ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one hg, pow_one]

private theorem powerClass_pow_six (u : K₆ˣ) : (powerClass 6 u) ^ 6 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 6 : K₆ˣ →* K₆ˣ).range) _).mpr ⟨u, rfl⟩

private theorem twoClass_pow_full : (powerClass 6 twoUnit)^6 = 1 := by
  have h := pow_orderOf_eq_one (powerClass 6 twoUnit)
  rw [show orderOf (powerClass 6 twoUnit) = 6 from orderOf_two_sextic_powerClass] at h
  exact h

private noncomputable def oddCyclic {ι : Type}
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) (i : ι) :
    Multiplicative (ZMod (e i)) →* PowerClassGroup K₆ 6 :=
  cyclicHom (e i) ((powerClass 6 (primeUnit (K := K₆) (p i) (hp i)))^(6/e i))
    (by rw [← pow_mul, Nat.div_mul_cancel (he i), powerClass_pow_six])

private noncomputable def sexticHom {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    Multiplicative (ZMod 6 × ((i : ι) → ZMod (e i))) →* PowerClassGroup K₆ 6 where
  toFun a := cyclicHom 6 _ twoClass_pow_full (Multiplicative.ofAdd a.toAdd.1) *
    ∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i))
  map_one' := by simp
  map_mul' a b := by
    change cyclicHom 6 _ twoClass_pow_full
        (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
      (∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i) *
        Multiplicative.ofAdd (b.toAdd.2 i))) = _
    rw [map_mul]
    simp only [map_mul, prod_mul_distrib]
    exact @mul_mul_mul_comm (PowerClassGroup K₆ 6) _ _ _ _ _

private theorem sexticHom_apply {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6)
    (a : Multiplicative (ZMod 6 × ((i : ι) → ZMod (e i)))) :
    sexticHom p hp e he a = (powerClass 6 twoUnit)^a.toAdd.1.val *
      ∏ i, ((powerClass 6 (primeUnit (K := K₆) (p i) (hp i)))^(6/e i))^
        (a.toAdd.2 i).val := rfl

/-- The sextic power-class subgroup for the baseline two and the selected divisor tests. -/
noncomputable def sexticPositiveClasses {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    PCSubgro K₆ 6 where
  carrier := (sexticHom p hp e he).range
  finite_carrier := Set.finite_range _

/-- The class of two belongs to the sextic eligibility subgroup. -/
theorem sexticPositiveClasses_two_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    powerClass 6 twoUnit ∈ (sexticPositiveClasses p hp e he).carrier := by
  change ∃ a, sexticHom p hp e he a = _
  refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
  rw [sexticHom_apply]
  norm_num [ZMod.val_one_eq_one_mod]

/-- Each indicated odd-prime class belongs to the positive-pattern subgroup. -/
theorem sexticPositiveClasses_odd_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) (i : ι) :
    (powerClass 6 (primeUnit (K := K₆) (p i) (hp i)))^(6/e i) ∈
      (sexticPositiveClasses p hp e he).carrier := by
  classical
  let v : (j : ι) → ZMod (e j) := Pi.single i 1
  let a : Multiplicative (ZMod 6 × ((j : ι) → ZMod (e j))) := Multiplicative.ofAdd (0, v)
  change ∃ a, sexticHom p hp e he a = _
  refine ⟨a, ?_⟩
  change cyclicHom 6 (powerClass 6 twoUnit) twoClass_pow_full 1 *
    (∏ j, oddCyclic p hp e he j (Multiplicative.ofAdd (v j))) = _
  rw [map_one, @one_mul (PowerClassGroup K₆ 6) _, prod_eq_single i]
  · have hv : v i = 1 := Pi.single_eq_same i 1
    rw [hv]
    exact cyclicHom_one _ _ _
  · intro j _ hji
    have hv : v j = 0 := Pi.single_eq_of_ne hji 1
    rw [hv]
    exact map_one _
  · simp

/-- The generator membership conditions imply containment of the whole subgroup. -/
theorem sexticPositiveClasses_le {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6)
    (H : Subgroup (PowerClassGroup K₆ 6))
    (htwo : powerClass 6 twoUnit ∈ H)
    (hodd : ∀ i, (powerClass 6 (primeUnit (K := K₆) (p i) (hp i)))^(6/e i) ∈ H) :
    (sexticPositiveClasses p hp e he).carrier ≤ H := by
  rintro _ ⟨a,rfl⟩
  rw [sexticHom_apply]
  apply H.mul_mem (H.pow_mem htwo _)
  let f (i : ι) : PowerClassGroup K₆ 6 :=
    ((powerClass 6 (primeUnit (K := K₆) (p i) (hp i)))^(6/e i))^(a.toAdd.2 i).val
  change (∏ i, f i) ∈ H
  exact Subgroup.prod_mem H (t := univ) (f := f) (fun i _ ↦ H.pow_mem (hodd i) _)

private theorem sexticHom_injective {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    Function.Injective (sexticHom p hp e he) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro a ha
  change sexticHom p hp e he a = 1 at ha
  let n (i : ι) := 6/e i * (a.toAdd.2 i).val
  let u := twoUnit^a.toAdd.1.val * ∏ i, primeUnit (K := K₆) (p i) (hp i) ^ n i
  rw [sexticHom_apply] at ha
  have hu : powerClass 6 u = 1 := by
    simpa only [u, n, map_mul, map_prod, map_pow, pow_mul] using ha
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 6 : K₆ˣ →* K₆ˣ).range) u).mp hu
  let P : Option ι → ℕ := fun i ↦ i.elim 2 p
  let E : Option ι → ℕ := fun i ↦ i.elim a.toAdd.1.val n
  have hP : ∀ i, (P i).Prime := by
    intro i
    cases i with
    | none => exact Nat.prime_two
    | some i => exact hp i
  have hPinj : Function.Injective P := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact False.elim (hoddPrime _ h.symm)
    · exact False.elim (hoddPrime _ h)
    · exact congrArg some (hinj h)
  have hz' : (z : K₆)^6 = ∏ j, (P j : K₆)^E j := by
    have hh := congrArg (fun w : K₆ˣ ↦ (w : K₆)) hz
    simpa [u, P, E, Fintype.prod_option, primeUnit] using hh
  have hcoords (i : ι) : a.toAdd.2 i = 0 := by
    have hd : 6 ∣ n i :=
      six_dvd_exponent_of_cyclotomic P hP hPinj E hz' (some i)
    have hscale : (6/e i) * e i = 6 := Nat.div_mul_cancel (he i)
    have hscalePos : 0 < 6/e i := by
      by_contra! h
      have : 6/e i = 0 := Nat.eq_zero_of_le_zero h
      simp [this] at hscale
    have hval : e i ∣ (a.toAdd.2 i).val :=
      Nat.dvd_of_mul_dvd_mul_left hscalePos (hscale.symm ▸ hd)
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hval (ZMod.val_lt _))
  simp only [hcoords, ZMod.val_zero, pow_zero, prod_const_one, mul_one] at ha
  have htwo : 6 ∣ a.toAdd.1.val := by
    simpa only [show orderOf (powerClass 6 twoUnit) = 6 from orderOf_two_sextic_powerClass]
      using orderOf_dvd_of_pow_eq_one ha
  have hfirst := (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt htwo (ZMod.val_lt _))
  change a = 1
  exact congrArg Multiplicative.ofAdd (Prod.ext hfirst (funext hcoords))

/-- The baseline order-six class and the independent odd-prime coordinates have
the indicated product order. -/
theorem sexticPositiveClasses_card {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hoddPrime : ∀ i, p i ≠ 2)
    (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    (sexticPositiveClasses p hp e he).card = 6 * ∏ i, e i := by
  classical
  rw [PCSubgro.card_eq_card]
  change Nat.card ↑((sexticHom p hp e he).range) = _
  calc
    _ = Nat.card (Multiplicative (ZMod 6 × ((i : ι) → ZMod (e i)))) :=
      (Nat.card_congr (Equiv.ofInjective _ (sexticHom_injective p hp hoddPrime hinj e he))).symm
    _ = _ := by
      change Nat.card (ZMod 6 × ((i : ι) → ZMod (e i))) = _
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_pi]

set_option backward.isDefEq.respectTransparency false in
/-- A sixth radical of two and the requested odd-prime radicals contribute
one cyclic factor each. -/
theorem sextic_positive_degree (Ω : Type) [Field Ω] [Algebra K₆ Ω] [IsAlgClosure K₆ Ω]
    {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 6) :
    Module.finrank K₆ ↥(kummerField K₆ Ω 6 (by decide) (sexticPositiveClasses p hp e he)) =
      6 * ∏ i, e i := by
  let : Algebra ℚ K₆ := CyclotomicField.algebra 6 ℚ
  have hz := IsCyclotomicExtension.zeta_spec 6 ℚ K₆
  have hroots : (primitiveRoots 6 K₆).Nonempty := ⟨_,(mem_primitiveRoots (by decide)).mpr hz⟩
  rw [finrank_kummer_field (K := K₆) (Omega := Ω) 6 (by decide) hroots,
    sexticPositiveClasses_card p hp hoddPrime hinj e he]

end RokickiConstant.SexticNonresidue

#print axioms RokickiConstant.SexticNonresidue.sextic_positive_degree
