/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleCleanup

/-! # An elementary diameter bound for single prime-tuple extensions -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.PrimeTupleSelberg

/-- Number of occupied residues of the fixed shifts. -/
def occupied (T : Finset ℕ) (p : ℕ) := (T.image (· % p)).card

/-- Usual Hardy–Littlewood local factor, evaluated at primes in the Euler product. -/
noncomputable def singularFactor (T : Finset ℕ) (p : ℕ) : ℝ :=
  (1 - occupied T p / (p:ℝ)) / (1 - (p:ℝ)⁻¹)^T.card

/-- Finite version with a strict auxiliary-prime cutoff. -/
noncomputable def singularPartial (T : Finset ℕ) (L : ℕ) : ℝ :=
  ∏ p ∈ (range L).filter Nat.Prime, singularFactor T p

private theorem occupied_le_mod (T : Finset ℕ) {p : ℕ} (hp : 0<p) : occupied T p ≤ p := by
  apply (card_le_card (t := range p) _).trans_eq (card_range _)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp)

private theorem singularFactor_nonneg (T : Finset ℕ) {p : ℕ} (hp : 1 < p) :
    0 ≤ singularFactor T p := by
  have hpr : (1:ℝ) < p := by exact_mod_cast hp
  have hν : (occupied T p : ℝ) ≤ p := by exact_mod_cast occupied_le_mod T (by omega : 0<p)
  unfold singularFactor
  exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hν))
    (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpr.le)) _)

/-- For primes above the diameter, the added residue is new and its correction
factor is at most one. All smaller primes cost at most p/(p−1). -/
private theorem factor_insert_le {T : Finset ℕ} {u H p : ℕ} (hu : u ∉ T)
    (huH : u ≤ H) (hT : ∀ a ∈ T, a ≤ H) (hp : 1 < p) :
    singularFactor (insert u T) p ≤ singularFactor T p *
      (if p ≤ H then (p:ℝ)/(p-1) else 1) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
  let v := occupied T p
  let v' := occupied (insert u T) p
  have hle : v ≤ v' := card_le_card (image_subset_image (subset_insert ..))
  have hν : (v : ℝ) ≤ v' := by exact_mod_cast hle
  unfold singularFactor
  change (1 - (v':ℝ)/p)/(1-(p:ℝ)⁻¹)^(insert u T).card ≤
    (1 - (v:ℝ)/p)/(1-(p:ℝ)⁻¹)^T.card * _
  rw [card_insert_of_notMem hu, pow_succ]
  have hpow := pow_pos hpos T.card
  split_ifs with small
  · field_simp
    nlinarith
  · have hnew : u % p ∉ T.image (· % p) := by
      intro hh
      obtain ⟨a, ha, he⟩ := mem_image.mp hh
      rw [Nat.mod_eq_of_lt (by have := hT a ha; omega), Nat.mod_eq_of_lt (by omega)] at he
      exact hu (he ▸ ha)
    have hnew' : v' = v+1 := by simp [v', v, occupied, image_insert, card_insert_of_notMem hnew]
    rw [hnew', Nat.cast_add, Nat.cast_one, mul_one]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) v]

private theorem telescopes (H : ℕ) : ∏ i ∈ range H, ((i:ℝ)+2)/(i+1) = H+1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [prod_range_succ,ih]
    push_cast
    field_simp
    ring

/-- Uniform elementary comparison of finite products; a diameter cap H
costs at most H+1 even when an extension is inadmissible. -/
theorem singularPartial_insert_le {T : Finset ℕ} {u H : ℕ} (hu : u ∉ T)
    (huH : u ≤ H) (hT : ∀ a ∈ T, a ≤ H) (L : ℕ) :
    singularPartial (insert u T) L ≤ singularPartial T L * (H+1) := by
  classical
  let P := (range L).filter Nat.Prime
  let f := fun p : ℕ ↦ (p:ℝ)/(p-1)
  have hprod : ∏ p ∈ P, (if p ≤ H then f p else 1) ≤ H+1 := by
    rw [← prod_filter]
    let I := (range H).image (· + 2)
    have hsub : P.filter (· ≤ H) ⊆ I := by
      intro p hp
      obtain ⟨hpP,hpH⟩ := mem_filter.mp hp
      have hlo := (mem_filter.mp hpP).2.two_le
      exact mem_image.mpr ⟨p-2,mem_range.mpr (by omega),by omega⟩
    have hge (x) (hx : x ∈ I) : 1 ≤ f x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      dsimp [f]
      push_cast
      apply (one_le_div (by linarith [Nat.cast_nonneg (α := ℝ) i] : (0:ℝ)<(i:ℝ)+2-1)).mpr
      linarith
    apply (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp ↦ zero_le_one.trans
      (hge _ (hsub hp))) (fun p hp _ ↦ hge p hp)).trans_eq
    rw [show I = (range H).image (· + 2) by rfl, prod_image (fun _ _ _ _ he ↦ Nat.add_right_cancel he)]
    convert telescopes H using 2 with i hi
    dsimp [f]
    push_cast
    ring_nf
  calc
    _ ≤ ∏ p ∈ P, (singularFactor T p * (if p ≤ H then f p else 1)) := by
      apply prod_le_prod₀
      · exact fun p hp ↦ singularFactor_nonneg _ (mem_filter.mp hp).2.one_lt
      · exact fun p hp ↦ factor_insert_le hu huH hT (mem_filter.mp hp).2.one_lt
    _ = _ := prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod
      (prod_nonneg fun p hp ↦ singularFactor_nonneg _ (mem_filter.mp hp).2.one_lt)

/-- The diameter inequality passes to ordinary Hardy–Littlewood singular
series when they are defined by the standard prime-cutoff products. -/
theorem singularLimit_insert_le {T : Finset ℕ} {u H : ℕ} (hu : u ∉ T)
    (huH : u ≤ H) (hT : ∀ a ∈ T, a ≤ H) {s t : ℝ}
    (hs : Tendsto (singularPartial T) atTop (𝓝 s))
    (ht : Tendsto (singularPartial (insert u T)) atTop (𝓝 t)) : t ≤ s*(H+1) :=
  le_of_tendsto_of_tendsto' ht (hs.mul_const _) (singularPartial_insert_le hu huH hT)

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.singularLimit_insert_le
