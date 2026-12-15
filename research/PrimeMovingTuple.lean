/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapThinTargets
import research.PrimeTripleSupport

/-! # A sieve for tuples with moving offsets and fixed cardinality -/

open Finset Filter Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

theorem difference_pos {T : Finset ℕ} {d : ℕ} (hd : d ∈ differences T) : 0 < d :=
  Nat.pos_of_ne_zero (mem_erase.mp hd).1

theorem difference_mem {T : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hlt : b < a) :
    a-b ∈ differences T :=
  mem_erase.mpr ⟨(Nat.sub_pos_of_lt hlt).ne',
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

private theorem difference_local (T : Finset ℕ) {B p : ℕ}
    (hB : 2*T.card ≤ B) (hp : p.Prime)
    (hd : ¬p ∣ Nat.factorial B * ∏ d ∈ differences T, d) :
    2*T.card < p ∧ localCount T p p = T.card := by
  let : Fact p.Prime := ⟨hp⟩
  have h (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hlt : b < a) :
      (a : ZMod p) ≠ b := by
    intro he
    have hdiv : p ∣ a-b := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, he, sub_self]
    exact hd (dvd_mul_of_dvd_right
      (hdiv.trans (dvd_prod_of_mem (fun d ↦ d) (difference_mem ha hb hlt))) _)
  refine ⟨hB.trans_lt (lt_of_not_ge fun h' ↦
    hd (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h') _)), ?_⟩
  rw [localCount_prime]
  apply card_image_of_injOn
  intro a ha b hb hab
  have he : (a:ZMod p) = b := neg_inj.mp hab
  exact le_antisymm (le_of_not_gt fun hl ↦ h _ _ ha hb hl he)
    (le_of_not_gt fun hl ↦ h _ _ hb ha hl he.symm)

private theorem many_shifts {r M : ℕ} (hr : 0 < r) (hM : Nat.factorial (r^4) ∣ M)
    (Z : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    roughDenominator r M Z ≤
      (∏ d ∈ D, tripleLoss d) * roughDenominator r (M * ∏ d ∈ D, d) Z := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    rw [prod_insert hd, prod_insert hd, mul_comm d, ← mul_assoc M]
    have hs := dimension_shift hr (hM.trans (dvd_mul_right M (∏ d ∈ D, d)))
      (hD d (mem_insert_self ..)) Z
    have hw : 0 ≤ ∏ e ∈ D, tripleLoss e :=
      prod_nonneg fun e he ↦ zero_le_one.trans (one_le_tripleLoss
        (hD e (mem_insert_of_mem he)))
    refine (ih (fun e he ↦ hD e (mem_insert_of_mem he))).trans ?_
    exact (mul_le_mul_of_nonneg_left hs hw).trans_eq (by ring)

private def cutoff (r : ℕ) := 2*r^2 + r^4
private def base (r : ℕ) := Nat.factorial (cutoff r)

private theorem weight_one (T : Finset ℕ) : 1 ≤ ∏ d ∈ differences T, tripleLoss d :=
  one_le_prod₀ fun _ hd ↦ one_le_tripleLoss (difference_pos hd)

private theorem moving_finite (X N : ℕ) (hN : 0 < N) {r : ℕ} (hr : 0 < r)
    (T : Finset ℕ) (hc : T.card = r) :
    ∃ G : ℝ, 1 ≤ G ∧ (log ((N:ℝ)+1) / base r)^r / 2 ≤ G ∧
      (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) X : ℝ) /
        (∏ d ∈ differences T, tripleLoss d) ≤
      (((base r*N)^r:ℕ):ℝ)+1 + X/G + ((((base r*N)^r:ℕ):ℝ)+1)^4 := by
  let M := base r
  let Z := (M*N)^r
  have hM : 0 < M := Nat.factorial_pos _
  have hZ : 0 < Z := pow_pos (Nat.mul_pos hM hN) _
  have hB : 2*T.card ≤ cutoff r := by rw [hc]; unfold cutoff; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]
  obtain ⟨G,hG,hrough,hcount⟩ := finite_bound_of_localCount T
    (M := M * ∏ d ∈ differences T, d) hZ (fun _ hp hd ↦ difference_local T hB hp hd) X
  rw [hc] at hrough
  have hw := weight_one T
  refine ⟨G * _, one_le_mul_of_one_le_of_one_le hG hw, ?_, ?_⟩
  · have ht := logarithmicDenominatorBound_proof r M (cutoff r) (M*N) N hM
      (by unfold cutoff; positivity) (Nat.le_add_right _ _)
      (fun p hp h ↦ Nat.dvd_factorial hp.pos h) le_rfl
    have hs := many_shifts hr (M := M)
      (Nat.factorial_dvd_factorial (Nat.le_add_left _ _)) Z (differences T)
      (fun _ hd ↦ difference_pos hd)
    rw [mul_comm G]
    simpa only [Nat.cast_add, Nat.cast_one] using (ht.trans hs).trans
      (mul_le_mul_of_nonneg_left hrough (zero_le_one.trans hw))
  · have h₁ := div_le_div_of_nonneg_right hcount (zero_le_one.trans hw)
    rw [add_div, add_div, div_div] at h₁
    refine h₁.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
    · exact div_le_self (by positivity) hw
    · exact (div_le_self (by positivity) hw).trans (div_le_self (by positivity) (one_le_pow₀ hG))

theorem movingTupleLaw_proof : movingTupleLaw := by
  intro r hr
  let P (X : ℕ) (y : ℝ) := ∃ T : Finset ℕ, T.card = r ∧ y =
    (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) X : ℝ) /
      (∏ d ∈ differences T, tripleLoss d)
  obtain ⟨C,hC⟩ := eventually_log_normalized_family (P := P) (M := base r)
    hr (Nat.factorial_pos _) (by
      rintro X N hN _ ⟨T,hT,rfl⟩
      exact moving_finite X N hN hr T hT)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with X hx hX T hT
  have ht := (hx _ ⟨T,hT,rfl⟩).trans (le_max_right 1 C)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_one.trans_le (weight_one T))] at ht
  exact ht

/-- The finite bound before fixing the dimension or choosing the sieve level. -/
theorem variable_tuple_bound (X N : ℕ) (hN : 0 < N) {r : ℕ} (hr : 0 < r)
    (T : Finset ℕ) (hc : T.card = r) :
    let M := Nat.factorial (2*r^2+r^4)
    ∃ G : ℝ, 1 ≤ G ∧ (log ((N:ℝ)+1) / M)^r / 2 ≤ G ∧
      (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) X : ℝ) /
        (∏ d ∈ differences T, tripleLoss d) ≤
      (((M*N)^r:ℕ):ℝ)+1 + X/G + ((((M*N)^r:ℕ):ℝ)+1)^4 :=
  moving_finite X N hN hr T hc

end RokickiConstant.PrimeTupleSelberg
