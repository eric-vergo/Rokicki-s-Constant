/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos240.Kummer
import research.TenthRadicals

/-! # Independent tenth radical coordinates -/

open Finset Erdos240.Kummer Towers.CField.KTheory
namespace RokickiConstant.TenthNonresidue

local notation "K₁₀" => CyclotomicField 10 ℚ
local notation "twoUnit" => Units.mk0 (2 : K₁₀) (by norm_num)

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

private theorem powerClass_pow_ten (u : K₁₀ˣ) : (powerClass 10 u) ^ 10 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 10 : K₁₀ˣ →* K₁₀ˣ).range) _).mpr ⟨u, rfl⟩

private theorem twoClass_pow_full : (powerClass 10 twoUnit) ^ 10 = 1 :=
  powerClass_pow_ten _

private theorem orderOf_two_tenth_powerClass : orderOf (powerClass 10 twoUnit) = 10 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one twoClass_pow_full)
  let m := orderOf (powerClass 10 twoUnit)
  have h : (powerClass 10 twoUnit) ^ m = 1 := pow_orderOf_eq_one _
  rw [← map_pow] at h
  obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 10 : K₁₀ˣ →* K₁₀ˣ).range) _).mp h
  have he : (z : K₁₀) ^ 10 = 2 ^ m := congrArg Units.val hz
  exact ten_dvd_exponent (ι := Unit) (fun _ ↦ 2) (fun _ ↦ Nat.prime_two)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ m) (by simpa using he) () (by decide)

private noncomputable def oddCyclic {ι : Type}
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) (i : ι) :
    Multiplicative (ZMod (e i)) →* PowerClassGroup K₁₀ 10 :=
  cyclicHom (e i) ((powerClass 10 (primeUnit (K := K₁₀) (p i) (hp i)))^(10/e i))
    (by rw [← pow_mul, Nat.div_mul_cancel (he i), powerClass_pow_ten])

private noncomputable def tenthHom {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) :
    Multiplicative (ZMod 10 × ((i : ι) → ZMod (e i))) →* PowerClassGroup K₁₀ 10 where
  toFun a := cyclicHom 10 _ twoClass_pow_full (Multiplicative.ofAdd a.toAdd.1) *
    ∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i))
  map_one' := by simp
  map_mul' a b := by
    change cyclicHom 10 _ twoClass_pow_full
        (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
      (∏ i, oddCyclic p hp e he i (Multiplicative.ofAdd (a.toAdd.2 i) *
        Multiplicative.ofAdd (b.toAdd.2 i))) = _
    rw [map_mul]
    simp only [map_mul, prod_mul_distrib]
    exact @mul_mul_mul_comm (PowerClassGroup K₁₀ 10) _ _ _ _ _

private theorem tenthHom_apply {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (a : Multiplicative (ZMod 10 × ((i : ι) → ZMod (e i)))) :
    tenthHom p hp e he a = (powerClass 10 twoUnit)^a.toAdd.1.val *
      ∏ i, ((powerClass 10 (primeUnit (K := K₁₀) (p i) (hp i)))^(10/e i))^
        (a.toAdd.2 i).val := rfl

/-- The tenth power-class subgroup for the baseline two and the selected divisor tests. -/
noncomputable def tenthPositiveClasses {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) :
    PCSubgro K₁₀ 10 where
  carrier := (tenthHom p hp e he).range
  finite_carrier := Set.finite_range _

/-- The class of two belongs to the tenth eligibility subgroup. -/
theorem tenthPositiveClasses_two_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) :
    powerClass 10 twoUnit ∈ (tenthPositiveClasses p hp e he).carrier := by
  change ∃ a, tenthHom p hp e he a = _
  refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
  rw [tenthHom_apply]
  norm_num [ZMod.val_one_eq_one_mod]

/-- Each indicated odd-prime class belongs to the positive-pattern subgroup. -/
theorem tenthPositiveClasses_odd_mem {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) (i : ι) :
    (powerClass 10 (primeUnit (K := K₁₀) (p i) (hp i)))^(10/e i) ∈
      (tenthPositiveClasses p hp e he).carrier := by
  classical
  let v : (j : ι) → ZMod (e j) := Pi.single i 1
  let a : Multiplicative (ZMod 10 × ((j : ι) → ZMod (e j))) := Multiplicative.ofAdd (0, v)
  change ∃ a, tenthHom p hp e he a = _
  refine ⟨a, ?_⟩
  change cyclicHom 10 (powerClass 10 twoUnit) twoClass_pow_full 1 *
    (∏ j, oddCyclic p hp e he j (Multiplicative.ofAdd (v j))) = _
  rw [map_one, @one_mul (PowerClassGroup K₁₀ 10) _, prod_eq_single i]
  · have hv : v i = 1 := Pi.single_eq_same i 1
    rw [hv]
    exact cyclicHom_one _ _ _
  · intro j _ hji
    have hv : v j = 0 := Pi.single_eq_of_ne hji 1
    rw [hv]
    exact map_one _
  · simp

/-- The generator membership conditions imply containment of the whole subgroup. -/
theorem tenthPositiveClasses_le {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (H : Subgroup (PowerClassGroup K₁₀ 10))
    (htwo : powerClass 10 twoUnit ∈ H)
    (hodd : ∀ i, (powerClass 10 (primeUnit (K := K₁₀) (p i) (hp i)))^(10/e i) ∈ H) :
    (tenthPositiveClasses p hp e he).carrier ≤ H := by
  rintro _ ⟨a,rfl⟩
  rw [tenthHom_apply]
  apply H.mul_mem (H.pow_mem htwo _)
  let f (i : ι) : PowerClassGroup K₁₀ 10 :=
    ((powerClass 10 (primeUnit (K := K₁₀) (p i) (hp i)))^(10/e i))^(a.toAdd.2 i).val
  change (∏ i, f i) ∈ H
  exact Subgroup.prod_mem H (t := univ) (f := f) (fun i _ ↦ H.pow_mem (hodd i) _)

private theorem tenthHom_injective {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (hf : ∀ i, p i = 5 → e i ∣ 5) :
    Function.Injective (tenthHom p hp e he) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro a ha
  change tenthHom p hp e he a = 1 at ha
  let n (i : ι) := 10/e i * (a.toAdd.2 i).val
  let u := twoUnit^a.toAdd.1.val * ∏ i, primeUnit (K := K₁₀) (p i) (hp i) ^ n i
  rw [tenthHom_apply] at ha
  have hu : powerClass 10 u = 1 := by
    simpa only [u, n, map_mul, map_prod, map_pow, pow_mul] using ha
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom 10 : K₁₀ˣ →* K₁₀ˣ).range) u).mp hu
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
  have hz' : (z : K₁₀)^10 = ∏ j, (P j : K₁₀)^E j := by
    have hh := congrArg (fun w : K₁₀ˣ ↦ (w : K₁₀)) hz
    simpa [u, P, E, Fintype.prod_option, primeUnit] using hh
  have hcoords (i : ι) : a.toAdd.2 i = 0 := by
    have hd : 10 ∣ n i := by
      by_cases hi5 : p i = 5
      · have h5 : 5 ∣ n i := five_dvd_exponent P hP hPinj E hz' (some i)
        have he5 := hf i hi5
        have hepos := NeZero.pos (e i)
        have hh := Nat.le_of_dvd (by decide : 0 < 5) he5
        have htwo : 2 ∣ 10 / e i := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp he5 with hh | hh <;>
            rw [hh] <;> decide
        have hn : 2 ∣ n i := dvd_mul_of_dvd_left htwo _
        omega
      · exact ten_dvd_exponent P hP hPinj E hz' (some i) hi5
    have hscale : (10/e i) * e i = 10 := Nat.div_mul_cancel (he i)
    have hscalePos : 0 < 10/e i := by
      by_contra! h
      have : 10/e i = 0 := Nat.eq_zero_of_le_zero h
      simp [this] at hscale
    have hval : e i ∣ (a.toAdd.2 i).val :=
      Nat.dvd_of_mul_dvd_mul_left hscalePos (hscale.symm ▸ hd)
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hval (ZMod.val_lt _))
  simp only [hcoords, ZMod.val_zero, pow_zero, prod_const_one, mul_one] at ha
  have htwo : 10 ∣ a.toAdd.1.val := by
    simpa only [show orderOf (powerClass 10 twoUnit) = 10 from orderOf_two_tenth_powerClass]
      using orderOf_dvd_of_pow_eq_one ha
  have hfirst := (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt htwo (ZMod.val_lt _))
  change a = 1
  exact congrArg Multiplicative.ofAdd (Prod.ext hfirst (funext hcoords))

/-- The baseline order-ten class and the independent odd-prime coordinates have
the indicated product order. -/
theorem tenthPositiveClasses_card {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hoddPrime : ∀ i, p i ≠ 2)
    (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (hf : ∀ i, p i = 5 → e i ∣ 5) :
    (tenthPositiveClasses p hp e he).card = 10 * ∏ i, e i := by
  classical
  rw [PCSubgro.card_eq_card]
  change Nat.card ↑((tenthHom p hp e he).range) = _
  calc
    _ = Nat.card (Multiplicative (ZMod 10 × ((i : ι) → ZMod (e i)))) :=
      (Nat.card_congr (Equiv.ofInjective _ (tenthHom_injective p hp hoddPrime hinj e he hf))).symm
    _ = _ := by
      change Nat.card (ZMod 10 × ((i : ι) → ZMod (e i))) = _
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_pi]

set_option backward.isDefEq.respectTransparency false in
/-- A tenth radical of two and the requested odd-prime radicals contribute
one cyclic factor each. -/
theorem tenth_positive_degree (Ω : Type) [Field Ω] [Algebra K₁₀ Ω] [IsAlgClosure K₁₀ Ω]
    {ι : Type} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hoddPrime : ∀ i, p i ≠ 2) (hinj : Function.Injective p) (e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10)
    (hf : ∀ i, p i = 5 → e i ∣ 5) :
    Module.finrank K₁₀ ↥(kummerField K₁₀ Ω 10 (by decide) (tenthPositiveClasses p hp e he)) =
      10 * ∏ i, e i := by
  let : Algebra ℚ K₁₀ := CyclotomicField.algebra 10 ℚ
  have hz := IsCyclotomicExtension.zeta_spec 10 ℚ K₁₀
  have hroots : (primitiveRoots 10 K₁₀).Nonempty := ⟨_,(mem_primitiveRoots (by decide)).mpr hz⟩
  rw [finrank_kummer_field (K := K₁₀) (Omega := Ω) 10 (by decide) hroots,
    tenthPositiveClasses_card p hp hoddPrime hinj e he hf]

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.tenth_positive_degree
