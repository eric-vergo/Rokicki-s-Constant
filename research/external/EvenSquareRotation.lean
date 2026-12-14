/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicTwoKernel
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Cancelling the rotation of a radical by a commutator -/

open IntermediateField
namespace RokickiConstant.EvenSquares

variable {K : Type} [Field K] [Algebra ℚ K]

private theorem commute_fix {τ : Gal(K/ℚ)} (ht : τ ∈ commutator Gal(K/ℚ))
    {x : K} (h : ∀ σ ρ : Gal(K/ℚ), σ (ρ x) = ρ (σ x)) : τ x = x := by
  let H : Subgroup Gal(K/ℚ) :=
    { carrier := {σ | σ x = x}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change a (b x) = x
        rw [show b x = x from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change a.symm x = x
        exact a.symm_apply_eq.mpr (show a x = x from ha).symm }
  have hle : commutator Gal(K/ℚ) ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [commutatorElement_def]
    change a (b (a⁻¹ (b⁻¹ x))) = x
    rw [h a⁻¹ b⁻¹]
    simp
  exact hle ht

theorem commutator_fix_square {τ : Gal(K/ℚ)} (ht : τ ∈ commutator Gal(K/ℚ))
    {x : K} {a : ℤ} (hx : x ^ 2 = a) : τ x = x := by
  have H (σ : Gal(K/ℚ)) : σ x = x ∨ σ x = -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hx, map_intCast]
  apply commute_fix ht
  intro σ ρ
  rcases H σ with hσ | hσ <;> rcases H ρ with hρ | hρ <;> simp [hσ, hρ]

theorem commutator_fix_root {τ : Gal(K/ℚ)} (ht : τ ∈ commutator Gal(K/ℚ))
    {x : K} {b : ℕ} (hb : 0 < b) (hx : x ^ b = 1) : τ x = x := by
  have hp : 0 < orderOf x := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hx) hb
  let : NeZero (orderOf x) := ⟨hp.ne'⟩
  have H (σ : Gal(K/ℚ)) := (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one
    (show σ x ^ orderOf x = 1 by rw [← map_pow, pow_orderOf_eq_one, map_one])
  apply commute_fix ht
  intro σ ρ
  obtain ⟨i, _, hi⟩ := H σ
  obtain ⟨j, _, hj⟩ := H ρ
  rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]

variable [FiniteDimensional ℚ K] [IsGalois ℚ K]

private theorem exists_moving_fourth {x : K} (hx : x ^ 4 = 2) :
    ∃ τ ∈ commutator Gal(K/ℚ), τ x ≠ x := by
  by_contra! h
  let L := fixedField (commutator Gal(K/ℚ))
  let : Algebra ℚ L := L.algebra'
  let e : Abelianization Gal(K/ℚ) ≃* Gal(L/ℚ) :=
    IsGalois.normalAutEquivQuotient (commutator Gal(K/ℚ))
  let : IsAbelianGalois ℚ L :=
    { is_comm := ⟨by
        intro a b
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨b, rfl⟩ := e.surjective b
        rw [← map_mul, ← map_mul, mul_comm]⟩ }
  let y : L := ⟨x, fun τ ↦ h τ.1 τ.2⟩
  exact DyadicNonresidue.fourth_ne_two_of_isAbelianGalois L y (Subtype.ext hx)

omit [FiniteDimensional ℚ K] [IsGalois ℚ K] in
private theorem rotate {n : ℕ} {x : K} (hx : x ≠ 0) {σ : Gal(K/ℚ)}
    (hσ : σ (x ^ n) = x ^ n) (hμ : ∀ z : K, z ^ n = 1 → σ z = z) :
    (σ x / x) ^ n = 1 ∧ ∀ j : ℕ, (σ ^ j) x = (σ x / x) ^ j * x := by
  have hv : (σ x / x) ^ n = 1 := by
    rw [div_pow, ← map_pow, hσ, div_self (pow_ne_zero _ hx)]
  refine ⟨hv, ?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hμ _ hv, pow_succ, mul_assoc,
      div_mul_cancel₀ _ hx]

/-- If an automorphism fixes the nth roots of unity and the square root of two, some
odd power agrees on a 2nth root of two with an element of the commutator subgroup. -/
theorem odd_power_matches {n : ℕ} (hn : 0 < n) {x : K} (hx : x ^ (2 * n) = 2)
    {σ : Gal(K/ℚ)} (hσ : σ (x ^ n) = x ^ n) (hμ : ∀ z : K, z ^ n = 1 → σ z = z) :
    ∃ k : ℕ, Odd k ∧ ∃ τ ∈ commutator Gal(K/ℚ), (σ ^ k) x = τ x := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 2 * n ≠ 0)] at hx
    exact (by norm_num : (0 : K) ≠ 2) hx
  obtain ⟨hv, hpow⟩ := rotate hx₀ hσ hμ
  by_cases ho : Odd n
  · refine ⟨n, ho, 1, Subgroup.one_mem _, ?_⟩
    rw [hpow, hv, one_mul]
    rfl
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
  have h4 : (x ^ m) ^ 4 = 2 := by rw [← pow_mul, show m * 4 = 2 * n by omega, hx]
  obtain ⟨τ, ht, hmove⟩ := exists_moving_fourth h4
  have h2 : (x ^ n) ^ 2 = ↑(2 : ℤ) := by rw [← pow_mul, mul_comm, hx, Int.cast_ofNat]
  have ht' := commutator_fix_square ht h2
  obtain ⟨hw, htpow⟩ := rotate hx₀ ht' (fun _ hz ↦ commutator_fix_root ht hn hz)
  let w := τ x / x
  have hd : orderOf w ∣ n := orderOf_dvd_of_pow_eq_one hw
  let : NeZero (orderOf w) := ⟨(Nat.pos_of_dvd_of_pos hd hn).ne'⟩
  obtain ⟨k, hk⟩ := hd
  have hkodd : Odd k := by
    by_contra h
    obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.mp h
    have he : m = orderOf w * l := by rw [hl, mul_add] at hk; omega
    have hw' : (τ x / x) ^ m = 1 := by rw [he, pow_mul, pow_orderOf_eq_one w, one_pow]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx₀)] at hw'
    exact hmove ((map_pow τ x m).trans hw')
  have hv' : ((σ x / x) ^ k) ^ orderOf w = 1 := by
    rw [← pow_mul, mul_comm k, ← hk, hv]
  obtain ⟨j, _, hj⟩ := (IsPrimitiveRoot.orderOf w).eq_pow_of_pow_eq_one hv'
  refine ⟨k, hkodd, τ ^ j, Subgroup.pow_mem _ ht _, ?_⟩
  rw [hpow, htpow, ← hj]

end RokickiConstant.EvenSquares
