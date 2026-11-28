/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.DyadicOddRadicals
import research.DyadicTwoKernel

/-! # Independent octic radical coordinates -/

open Finset Erdos240.Kummer Towers.CField.KTheory
namespace RokickiConstant.DyadicNonresidue

local notation "K₈" => CyclotomicField 8 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₈) (by norm_num)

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

private theorem powerClass_pow_eight (u : K₈ˣ) : (powerClass 8 u) ^ 8 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 8 : K₈ˣ →* K₈ˣ).range) _).mpr ⟨u, rfl⟩

private theorem twoClass_pow_four : (powerClass 8 twoUnit)^4 = 1 := by
  have h := pow_orderOf_eq_one (powerClass 8 twoUnit)
  rw [show orderOf (powerClass 8 twoUnit) = 4 from orderOf_two_octic_powerClass] at h
  exact h

private theorem pow_dvd_eight {e : ℕ} (he : e ≤ 3) : 2^e ∣ 8 :=
  pow_dvd_pow 2 he

private noncomputable def oddCyclic {ι : Type}
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) (i : ι) :
    Multiplicative (ZMod (2^e i)) →* PowerClassGroup K₈ 8 :=
  cyclicHom (2^e i) ((powerClass 8 (primeUnit (K := K₈) (p i) (hp i)))^(8/2^e i))
    (by rw [← pow_mul, Nat.div_mul_cancel (pow_dvd_eight (he i)), powerClass_pow_eight])

private noncomputable def octicHom {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    Multiplicative (ZMod 4 × ((i : ι) → ZMod (2^e i))) →* PowerClassGroup K₈ 8 where
  toFun a := cyclicHom 4 _ twoClass_pow_four (Multiplicative.ofAdd a.toAdd.1) *
    ∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i))
  map_one' := by simp
  map_mul' a b := by
    change cyclicHom 4 _ twoClass_pow_four
        (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
      (∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i) *
        Multiplicative.ofAdd (b.toAdd.2 i))) = _
    rw [map_mul]
    simp only [map_mul, prod_mul_distrib]
    exact @mul_mul_mul_comm (PowerClassGroup K₈ 8) _ _ _ _ _

private theorem octicHom_apply {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3)
    (a : Multiplicative (ZMod 4 × ((i : ι) → ZMod (2^e i)))) :
    octicHom p hp e he a = (powerClass 8 twoUnit)^a.toAdd.1.val *
      ∏ i, ((powerClass 8 (primeUnit (K := K₈) (p i) (hp i)))^(8/2^e i))^
        (a.toAdd.2 i).val := rfl

/-- The octic power-class subgroup for the baseline two and the selected dyadic tests. -/
noncomputable def octicPositiveClasses {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    PCSubgro K₈ 8 where
  carrier := (octicHom p hp e he).range
  finite_carrier := Set.finite_range _

/-- The class of two belongs to the octic eligibility subgroup. -/
theorem octicPositiveClasses_two_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    powerClass 8 twoUnit ∈ (octicPositiveClasses p hp e he).carrier := by
  change ∃ a, octicHom p hp e he a = _
  refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
  rw [octicHom_apply]
  norm_num [ZMod.val_one_eq_one_mod]

/-- Each indicated odd-prime class belongs to the positive-pattern subgroup. -/
theorem octicPositiveClasses_odd_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) (i : ι) :
    (powerClass 8 (primeUnit (K := K₈) (p i) (hp i)))^(8/2^e i) ∈
      (octicPositiveClasses p hp e he).carrier := by
  classical
  let v : (j : ι) → ZMod (2^e j) := Pi.single i 1
  let a : Multiplicative (ZMod 4 × ((j : ι) → ZMod (2^e j))) := Multiplicative.ofAdd (0, v)
  change ∃ a, octicHom p hp e he a = _
  refine ⟨a, ?_⟩
  change cyclicHom 4 (powerClass 8 twoUnit) twoClass_pow_four 1 *
    (∏ j, oddCyclic p hp e he j (Multiplicative.ofAdd (v j))) = _
  rw [map_one, @one_mul (PowerClassGroup K₈ 8) _, prod_eq_single i]
  · have hv : v i = 1 := Pi.single_eq_same i 1
    rw [hv]
    exact cyclicHom_one _ _ _
  · intro j _ hji
    have hv : v j = 0 := Pi.single_eq_of_ne hji 1
    rw [hv]
    exact map_one _
  · simp

/-- The generator membership conditions imply containment of the whole subgroup. -/
theorem octicPositiveClasses_le {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ 3)
    (H : Subgroup (PowerClassGroup K₈ 8))
    (htwo : powerClass 8 twoUnit ∈ H)
    (hodd : ∀ i, (powerClass 8 (primeUnit (K := K₈) (p i) (hp i)))^(8/2^e i) ∈ H) :
    (octicPositiveClasses p hp e he).carrier ≤ H := by
  rintro _ ⟨a,rfl⟩
  rw [octicHom_apply]
  apply H.mul_mem (H.pow_mem htwo _)
  let f (i : ι) : PowerClassGroup K₈ 8 :=
    ((powerClass 8 (primeUnit (K := K₈) (p i) (hp i)))^(8/2^e i))^(a.toAdd.2 i).val
  change (∏ i, f i) ∈ H
  exact Subgroup.prod_mem H (t := univ) (f := f) (fun i _ ↦ H.pow_mem (hodd i) _)

private theorem octicHom_injective {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    Function.Injective (octicHom p hp e he) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro a ha
  change octicHom p hp e he a = 1 at ha
  let n (i : ι) := 8/2^e i * (a.toAdd.2 i).val
  let u := twoUnit^a.toAdd.1.val * ∏ i, primeUnit (K := K₈) (p i) (hp i) ^ n i
  rw [octicHom_apply] at ha
  have hu : powerClass 8 u = 1 := by
    simpa only [u, n, map_mul, map_prod, map_pow, pow_mul] using ha
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 8 : K₈ˣ →* K₈ˣ).range) u).mp hu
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
  have hz' : (z : K₈)^8 = ∏ j, (P j : K₈)^E j := by
    have hh := congrArg (fun w : K₈ˣ ↦ (w : K₈)) hz
    simpa [u, P, E, Fintype.prod_option, primeUnit] using hh
  have hcoords (i : ι) : a.toAdd.2 i = 0 := by
    have hd : 8 ∣ n i :=
      dvd_exponent_of_dyadic_prime 3 P hP hPinj E 8 hz' (some i) (hoddPrime i)
    have hscale : (8/2^e i) * 2^e i = 8 := Nat.div_mul_cancel (pow_dvd_eight (he i))
    have hscalePos : 0 < 8/2^e i := by
      by_contra! h
      have : 8/2^e i = 0 := Nat.eq_zero_of_le_zero h
      simp [this] at hscale
    have hval : 2^e i ∣ (a.toAdd.2 i).val :=
      Nat.dvd_of_mul_dvd_mul_left hscalePos (hscale.symm ▸ hd)
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hval (ZMod.val_lt _))
  simp only [hcoords, ZMod.val_zero, pow_zero, prod_const_one, mul_one] at ha
  have htwo : 4 ∣ a.toAdd.1.val := by
    simpa only [show orderOf (powerClass 8 twoUnit) = 4 from orderOf_two_octic_powerClass]
      using orderOf_dvd_of_pow_eq_one ha
  have hfirst := (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt htwo (ZMod.val_lt _))
  change a = 1
  exact congrArg Multiplicative.ofAdd (Prod.ext hfirst (funext hcoords))

/-- The baseline order-four class and the independent odd-prime coordinates have
the indicated product order. -/
theorem octicPositiveClasses_card {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hoddPrime : ∀ i, p i ≠ 2)
    (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    (octicPositiveClasses p hp e he).card = 4 * ∏ i, 2^e i := by
  classical
  rw [PCSubgro.card_eq_card]
  change Nat.card ↑((octicHom p hp e he).range) = _
  calc
    _ = Nat.card (Multiplicative (ZMod 4 × ((i : ι) → ZMod (2^e i)))) :=
      (Nat.card_congr (Equiv.ofInjective _ (octicHom_injective p hp hoddPrime hinj e he))).symm
    _ = _ := by
      change Nat.card (ZMod 4 × ((i : ι) → ZMod (2^e i))) = _
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_pi]

set_option backward.isDefEq.respectTransparency false in
/-- An eighth radical of two and the requested odd-prime radicals contribute
one cyclic factor each. -/
theorem octic_positive_degree (Ω : Type) [Field Ω] [Algebra K₈ Ω] [IsAlgClosure K₈ Ω]
    {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    Module.finrank K₈ ↥(kummerField K₈ Ω 8 (by decide) (octicPositiveClasses p hp e he)) =
      4 * ∏ i, 2^e i := by
  let : Algebra ℚ K₈ := CyclotomicField.algebra 8 ℚ
  have hz := IsCyclotomicExtension.zeta_spec 8 ℚ K₈
  have hroots : (primitiveRoots 8 K₈).Nonempty := ⟨_,(mem_primitiveRoots (by decide)).mpr hz⟩
  rw [finrank_kummer_field (K := K₈) (Omega := Ω) 8 (by decide) hroots,
    octicPositiveClasses_card p hp hoddPrime hinj e he]

end RokickiConstant.DyadicNonresidue

#print axioms RokickiConstant.DyadicNonresidue.octic_positive_degree
