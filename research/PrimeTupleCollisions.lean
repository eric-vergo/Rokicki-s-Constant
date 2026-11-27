/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleHarmonic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries

/-! # Harmonic mass of tuples with squarefree product -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Two labelled selections of a coordinate. Selecting the same coordinate
twice tests divisibility by the square. -/
def collisionMod {r : ℕ} (p : ℕ) (i j k : Fin r) : ℕ :=
  (if k = i then p else 1) * (if k = j then p else 1)

/-- A nonsquarefree tuple product has an explicit single or double-coordinate witness. -/
theorem exists_collision {r : ℕ} (t : Fin r → ℕ) (h : ¬ Squarefree (∏ i, t i)) :
    ∃ (p : ℕ) (i j : Fin r), p.Prime ∧ ∀ k, collisionMod p i j k ∣ t k := by
  classical
  by_contra! H
  apply h
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    change IsRelPrime (t i) (t j)
    rw [← Nat.coprime_iff_isRelPrime]
    by_contra hn
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨k, hk⟩ := H p i j hp
    by_cases hki : k = i
    · subst k
      exact hk (by simpa [collisionMod, hij] using hpi)
    by_cases hkj : k = j
    · subst k
      exact hk (by simpa [collisionMod, hij.symm] using hpj)
    simp [collisionMod, hki, hkj] at hk
  · intro i hi
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    obtain ⟨k, hk⟩ := H p i i hp
    by_cases hki : k = i
    · subst k
      exact hk (by simpa [collisionMod] using hd)
    simp [collisionMod, hki] at hk

private theorem collision_cost {r : ℕ} (p : ℕ) (i j : Fin r) :
    (∏ k, ((collisionMod p i j k : ℕ) : ℝ)⁻¹) = ((p : ℝ) ^ 2)⁻¹ := by
  have hp (a : Fin r) : (∏ k, ((if k = a then p else 1 : ℕ) : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    simp
  simp only [collisionMod, Nat.cast_mul, mul_inv_rev, Finset.prod_mul_distrib, hp, pow_two]

private theorem weighted_cover {α β : Type*} [DecidableEq α] (S : Finset α)
    (E : Finset β) (event : β → Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (cover : ∀ x ∈ S, ∃ e ∈ E, x ∈ event e) :
    ∑ x ∈ S, w x ≤ ∑ e ∈ E, ∑ x ∈ event e, w x := by
  classical
  calc
    _ ≤ ∑ x ∈ S, ∑ e ∈ E, if x ∈ event e then w x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨e, he, hx'⟩ := cover x hx
      have H := single_le_sum (s := E) (f := fun e ↦ if x ∈ event e then w x else 0)
        (fun j _ ↦ by split_ifs <;> first | exact hw _ | exact le_rfl) he
      simpa [hx'] using H
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (mem_filter.mp hx).2)
        (fun x _ _ ↦ hw x)

/-- Finite squarefree lower bound at half the unrestricted harmonic mass.
The modulus contains every prime up to B. -/
def squarefreeMassLower : Prop := ∀ (r M B Y : ℕ), 0 < B → 2 * r ^ 2 ≤ B →
    (∀ p : ℕ, p.Prime → p ≤ B → p ∣ M) →
    reciprocalMass (harmonicSupport M Y) ^ r / 2 ≤
      ∑ t ∈ (Fintype.piFinset fun _ : Fin r ↦ harmonicSupport M Y).filter
        (fun t ↦ Squarefree (∏ i, t i)), ∏ i, (t i : ℝ)⁻¹

theorem squarefreeMassLower_proof : squarefreeMassLower := by
  classical
  intro r M B Y hB hrB hM
  let S := harmonicSupport M Y
  let V := Fintype.piFinset fun _ : Fin r ↦ S
  let bad := V.filter fun t ↦ ¬ Squarefree (∏ i, t i)
  let w := fun t : Fin r → ℕ ↦ ∏ i, (t i : ℝ)⁻¹
  let K := Ioc B (max B Y)
  let E := K ×ˢ (univ : Finset (Fin r × Fin r))
  let event := fun e : ℕ × (Fin r × Fin r) ↦ Fintype.piFinset
    fun k ↦ S.filter (collisionMod e.1 e.2.1 e.2.2 k ∣ ·)
  have hw (t) : 0 ≤ w t := by dsimp [w]; positivity
  have cover (t) (ht : t ∈ bad) : ∃ e ∈ E, t ∈ event e := by
    obtain ⟨htV, htbad⟩ := mem_filter.mp ht
    obtain ⟨p,i,j,hp,hdiv⟩ := exists_collision t htbad
    have hiS := Fintype.mem_piFinset.mp htV i
    obtain ⟨hiY, hiM⟩ := mem_filter.mp hiS
    have hpTi : p ∣ t i := dvd_trans (by by_cases h : i = j <;> simp [collisionMod, h]) (hdiv i)
    have hlo : B < p := by
      by_contra! hh
      exact hp.not_dvd_one ((Nat.coprime_iff_isRelPrime.mp hiM hpTi (hM p hp hh)).dvd)
    have hhi := (Nat.le_of_dvd (mem_Icc.mp hiY).1 hpTi).trans (mem_Icc.mp hiY).2
    refine ⟨(p,i,j), mem_product.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi.trans (le_max_right ..)⟩,
      mem_univ _⟩, Fintype.mem_piFinset.mpr fun k ↦ ?_⟩
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp htV k, hdiv k⟩
  let A := reciprocalMass S ^ r
  have hA : 0 ≤ A := by dsimp [A, reciprocalMass]; positivity
  have hbad : ∑ t ∈ bad, w t ≤ A / 2 := by
    apply (weighted_cover bad E event w hw cover).trans
    calc
      _ ≤ ∑ e ∈ E, ((e.1 : ℝ) ^ 2)⁻¹ * A := by
        apply sum_le_sum
        intro e he
        obtain ⟨p,i,j⟩ := e
        have hpos : 0 < p := hB.trans (mem_Ioc.mp (mem_product.mp he).1).1
        have H := reciprocalMass_tuple_multiples_le M Y (collisionMod p i j)
          (fun k ↦ by simp only [collisionMod]; positivity)
        rw [collision_cost] at H
        exact H
      _ = (∑ p ∈ K, ((p : ℝ) ^ 2)⁻¹) * ((r : ℝ)^2 * A) := by
        rw [sum_mul]
        simp only [E, sum_product, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ (B : ℝ)⁻¹ * ((r : ℝ)^2 * A) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (sum_Ioc_inv_sq_le_sub hB.ne' (le_max_left B Y)).trans
          (sub_le_self _ (by positivity))
      _ ≤ _ := by
        have hBr : (0 : ℝ) < B := by exact_mod_cast hB
        have hcost : 2 * (r : ℝ)^2 ≤ B := by exact_mod_cast hrB
        rw [← mul_assoc, ← div_eq_inv_mul]
        calc
          _ ≤ (1 / 2 : ℝ) * A := by
            apply mul_le_mul_of_nonneg_right _ hA
            rw [div_le_div_iff₀ hBr (by norm_num)]
            linarith
          _ = _ := by ring
  have htotal : ∑ t ∈ V, w t = A := by
    dsimp [V,w,A,reciprocalMass]
    rw [← Finset.prod_univ_sum _ (fun (_ : Fin r) (j : ℕ) ↦ (j : ℝ)⁻¹)]
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not V (fun t ↦ Squarefree (∏ i, t i)) w
  change A / 2 ≤ ∑ t ∈ V.filter (fun t ↦ Squarefree (∏ i, t i)), w t
  change ∑ t ∈ V.filter (fun t ↦ ¬ Squarefree (∏ i, t i)), w t ≤ A / 2 at hbad
  linarith

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.squarefreeMassLower_proof
