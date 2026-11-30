/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.DyadicOddRadicals
import research.DyadicTwoOrder

/-! # Independent dyadic radical coordinates -/

open Finset Erdos240.Kummer Towers.CField.KTheory
namespace RokickiConstant.DyadicNonresidue

variable (k : ℕ)
local notation "radix" => (2 ^ k : ℕ)
local notation "halfRadix" => (2 ^ (k-1) : ℕ)
local notation "Kdy" => CyclotomicField radix ℚ
local notation "twoUnit" => Units.mk0 (2 : Kdy) (by norm_num)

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

private theorem powerClass_pow_radix {F : Type*} [Field F] (n : ℕ) (u : Fˣ) :
    (powerClass n u) ^ n = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff
    (N := (powMonoidHom n : Fˣ →* Fˣ).range) _).mpr ⟨u, rfl⟩

private theorem twoClass_pow_half (hk : 3 ≤ k) : (powerClass radix twoUnit)^halfRadix = 1 := by
  have h := pow_orderOf_eq_one (powerClass radix twoUnit)
  rw [show orderOf (powerClass radix twoUnit) = halfRadix from orderOf_two_dyadic_powerClass k hk] at h
  exact h

private theorem pow_dvd_radix {e : ℕ} (he : e ≤ k) : 2^e ∣ radix :=
  pow_dvd_pow 2 he

private noncomputable def oddCyclic {ι : Type}
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k) (i : ι) :
    Multiplicative (ZMod (2^e i)) →* PowerClassGroup Kdy radix :=
  cyclicHom (2^e i) ((powerClass radix (primeUnit (K := Kdy) (p i) (hp i)))^(radix/2^e i))
    (by rw [← pow_mul, Nat.div_mul_cancel (pow_dvd_radix k (he i)), powerClass_pow_radix])

private noncomputable def dyadicHom (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    Multiplicative (ZMod halfRadix × ((i : ι) → ZMod (2^e i))) →* PowerClassGroup Kdy radix where
  toFun a := cyclicHom halfRadix _ (twoClass_pow_half k hk) (Multiplicative.ofAdd a.toAdd.1) *
    ∏ i, oddCyclic k p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i))
  map_one' := by simp
  map_mul' a b := by
    change cyclicHom halfRadix _ (twoClass_pow_half k hk)
        (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
      (∏ i, oddCyclic k p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i) *
        Multiplicative.ofAdd (b.toAdd.2 i))) = _
    rw [map_mul]
    simp only [map_mul, prod_mul_distrib]
    exact @mul_mul_mul_comm (PowerClassGroup Kdy radix) _ _ _ _ _

private theorem dyadicHom_apply (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k)
    (a : Multiplicative (ZMod halfRadix × ((i : ι) → ZMod (2^e i)))) :
    dyadicHom k hk p hp e he a = (powerClass radix twoUnit)^a.toAdd.1.val *
      ∏ i, ((powerClass radix (primeUnit (K := Kdy) (p i) (hp i)))^(radix/2^e i))^
        (a.toAdd.2 i).val := rfl

/-- The dyadic power-class subgroup for the baseline two and the selected dyadic tests. -/
noncomputable def dyadicPositiveClasses (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    PCSubgro Kdy radix where
  carrier := (dyadicHom k hk p hp e he).range
  finite_carrier := Set.finite_range _

/-- The class of two belongs to the dyadic eligibility subgroup. -/
theorem dyadicPositiveClasses_two_mem (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    powerClass radix twoUnit ∈ (dyadicPositiveClasses k hk p hp e he).carrier := by
  change ∃ a, dyadicHom k hk p hp e he a = _
  refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
  rw [dyadicHom_apply]
  change _ ^ (1 : ZMod halfRadix).val * (∏ i, _ ^ (0 : ZMod (2^e i)).val) = _
  simp [ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one (twoClass_pow_half k hk)]

/-- Each indicated odd-prime class belongs to the positive-pattern subgroup. -/
theorem dyadicPositiveClasses_odd_mem (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k) (i : ι) :
    (powerClass radix (primeUnit (K := Kdy) (p i) (hp i)))^(radix/2^e i) ∈
      (dyadicPositiveClasses k hk p hp e he).carrier := by
  classical
  let v : (j : ι) → ZMod (2^e j) := Pi.single i 1
  let a : Multiplicative (ZMod halfRadix × ((j : ι) → ZMod (2^e j))) := Multiplicative.ofAdd (0, v)
  change ∃ a, dyadicHom k hk p hp e he a = _
  refine ⟨a, ?_⟩
  change cyclicHom halfRadix (powerClass radix twoUnit) (twoClass_pow_half k hk) 1 *
    (∏ j, oddCyclic k p hp e he j (Multiplicative.ofAdd (v j))) = _
  rw [map_one, @one_mul (PowerClassGroup Kdy radix) _, prod_eq_single i]
  · have hv : v i = 1 := Pi.single_eq_same i 1
    rw [hv]
    exact cyclicHom_one _ _ _
  · intro j _ hji
    have hv : v j = 0 := Pi.single_eq_of_ne hji 1
    rw [hv]
    exact map_one _
  · simp

/-- The generator membership conditions imply containment of the whole subgroup. -/
theorem dyadicPositiveClasses_le (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) (he : ∀ i, e i ≤ k)
    (H : Subgroup (PowerClassGroup Kdy radix))
    (htwo : powerClass radix twoUnit ∈ H)
    (hodd : ∀ i, (powerClass radix (primeUnit (K := Kdy) (p i) (hp i)))^(radix/2^e i) ∈ H) :
    (dyadicPositiveClasses k hk p hp e he).carrier ≤ H := by
  rintro _ ⟨a,rfl⟩
  rw [dyadicHom_apply]
  apply H.mul_mem (H.pow_mem htwo _)
  let f (i : ι) : PowerClassGroup Kdy radix :=
    ((powerClass radix (primeUnit (K := Kdy) (p i) (hp i)))^(radix/2^e i))^(a.toAdd.2 i).val
  change (∏ i, f i) ∈ H
  exact Subgroup.prod_mem H (t := univ) (f := f) (fun i _ ↦ H.pow_mem (hodd i) _)

private theorem dyadicHom_injective (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    Function.Injective (dyadicHom k hk p hp e he) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro a ha
  change dyadicHom k hk p hp e he a = 1 at ha
  let n (i : ι) := radix/2^e i * (a.toAdd.2 i).val
  let u := twoUnit^a.toAdd.1.val * ∏ i, primeUnit (K := Kdy) (p i) (hp i) ^ n i
  rw [dyadicHom_apply] at ha
  have hu : powerClass radix u = 1 := by
    simpa only [u, n, map_mul, map_prod, map_pow, pow_mul] using ha
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom radix : Kdyˣ →* Kdyˣ).range) u).mp hu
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
  have hz' : (z : Kdy)^radix = ∏ j, (P j : Kdy)^E j := by
    have hh := congrArg (fun w : Kdyˣ ↦ (w : Kdy)) hz
    simpa [u, P, E, Fintype.prod_option, primeUnit] using hh
  have hcoords (i : ι) : a.toAdd.2 i = 0 := by
    have hd : radix ∣ n i :=
      dvd_exponent_of_dyadic_prime k P hP hPinj E radix hz' (some i) (hoddPrime i)
    have hscale : (radix/2^e i) * 2^e i = radix := Nat.div_mul_cancel (pow_dvd_radix k (he i))
    have hscalePos : 0 < radix/2^e i := by
      by_contra! h
      have : radix/2^e i = 0 := Nat.eq_zero_of_le_zero h
      have hn : 0 < radix := by positivity
      simp [this] at hscale
      omega
    have hval : 2^e i ∣ (a.toAdd.2 i).val :=
      Nat.dvd_of_mul_dvd_mul_left hscalePos (hscale.symm ▸ hd)
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hval (ZMod.val_lt _))
  simp only [hcoords, ZMod.val_zero, pow_zero, prod_const_one, mul_one] at ha
  have htwo : halfRadix ∣ a.toAdd.1.val := by
    simpa only [show orderOf (powerClass radix twoUnit) = halfRadix from orderOf_two_dyadic_powerClass k hk]
      using orderOf_dvd_of_pow_eq_one ha
  have hfirst := (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt htwo (ZMod.val_lt _))
  change a = 1
  exact congrArg Multiplicative.ofAdd (Prod.ext hfirst (funext hcoords))

/-- The baseline class of two and the independent odd-prime coordinates have
the indicated product order. -/
theorem dyadicPositiveClasses_card (hk : 3 ≤ k) {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hoddPrime : ∀ i, p i ≠ 2)
    (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    (dyadicPositiveClasses k hk p hp e he).card = halfRadix * ∏ i, 2^e i := by
  classical
  rw [PCSubgro.card_eq_card]
  change Nat.card ↑((dyadicHom k hk p hp e he).range) = _
  calc
    _ = Nat.card (Multiplicative (ZMod halfRadix × ((i : ι) → ZMod (2^e i)))) :=
      (Nat.card_congr (Equiv.ofInjective _ (dyadicHom_injective k hk p hp hoddPrime hinj e he))).symm
    _ = _ := by
      change Nat.card (ZMod halfRadix × ((i : ι) → ZMod (2^e i))) = _
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_pi]

set_option backward.isDefEq.respectTransparency false in
/-- A dyadic radical of two and the requested odd-prime radicals contribute
one cyclic factor each. -/
theorem dyadic_positive_degree (hk : 3 ≤ k) (Ω : Type) [Field Ω] [Algebra Kdy Ω] [IsAlgClosure Kdy Ω]
    {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    Module.finrank Kdy ↥(kummerField Kdy Ω radix (by positivity) (dyadicPositiveClasses k hk p hp e he)) =
      halfRadix * ∏ i, 2^e i := by
  let : Algebra ℚ Kdy := CyclotomicField.algebra radix ℚ
  have hz := IsCyclotomicExtension.zeta_spec radix ℚ Kdy
  have hroots : (primitiveRoots radix Kdy).Nonempty := ⟨_,(mem_primitiveRoots (by positivity)).mpr hz⟩
  rw [finrank_kummer_field (K := Kdy) (Omega := Ω) radix (by positivity) hroots,
    dyadicPositiveClasses_card k hk p hp hoddPrime hinj e he]

end RokickiConstant.DyadicNonresidue

#print axioms RokickiConstant.DyadicNonresidue.dyadic_positive_degree
