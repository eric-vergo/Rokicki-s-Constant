/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleKernelCRT
import RokickiConstant.General.LeastNonresidue

/-! # A finite quadratic-character sieve for large least nonresidues -/

namespace RokickiConstant.LeastNonresidueSieve
open Finset PrimeTupleSelberg

/-- The actual odd primes below the strict height cutoff with least nonsquare above y. -/
noncomputable def exceptional (X y : ℕ) : Finset ℕ :=
  (range X).filter fun p ↦ p.Prime ∧ 2 < p ∧ y < leastNonresidue p

/-- Every auxiliary prime congruent to one modulo four reads +1 on the survivors. -/
theorem quadraticChar_eq_one_of_mem {X y p q : ℕ} (hp : p ∈ exceptional X y)
    [hq : Fact q.Prime] (hq4 : q % 4 = 1) (hqy : q ≤ y) :
    quadraticChar (ZMod q) (p : ZMod q) = 1 := by
  obtain ⟨_, hpP, hodd, hlarge⟩ := mem_filter.mp hp
  let : Fact p.Prime := ⟨hpP⟩
  have hqp : q < p := lt_trans (lt_of_le_of_lt hqy hlarge) (leastNonresidue_lt (by omega))
  have hn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (Nat.ne_of_lt hqp) ((Nat.prime_dvd_prime_iff_eq hq.out hpP).mp h)
  apply (quadraticChar_one_iff_isSquare hn).2
  have hs := isSquare_of_lt_leastNonresidue (p := p) hq.out.pos (lt_of_le_of_lt hqy hlarge)
  have H := (isSquare_prime_iff hpP hq.out (by omega) (by omega) (by omega)).mp hs
  exact H.mpr (by omega)


/-- The quadratic character on integer inputs, with the prime witness carried locally. -/
noncomputable def weight (q n : ℕ) : ℝ :=
  if h : q.Prime then
    have : Fact q.Prime := ⟨h⟩
    (quadraticChar (ZMod q) (n : ZMod q) : ℤ)
  else 0

private theorem correlation (a b : Finset ℕ)
    (h : ∀ q ∈ a ∪ b, q.Prime ∧ q % 4 = 1) (X : ℕ) :
    ∑ n ∈ range X, (∏ q ∈ a, weight q n) * (∏ q ∈ b, weight q n) ≤
      (if a = b then (X : ℝ) else 0) + (∏ q ∈ a ∪ b, (q : ℝ)) := by
  classical
  let U := a ∪ b
  have hq (i : U) := (h i i.property).1
  let (i : U) : Fact i.val.Prime := ⟨hq i⟩
  let u (i : U) (x : ZMod i.val) : ℝ := (quadraticChar (ZMod i.val) x : ℤ)
  let g (i : U) : ℝ := (∑ x, u i x ^ 2) / i.val
  have hi (i : U) : 0 < (i.val : ℝ) := by exact_mod_cast (hq i).pos
  have ub (i : U) (x) : |u i x| ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx, u]
    · change |((quadraticChar (ZMod i.val) x : ℤ) : ℝ)| ≤ 1
      rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  have h₁ (i : U) : ∑ x, u i x = 0 := by
    dsimp [u]
    rw [← Int.cast_sum, quadraticChar_sum_zero]
    · simp
    · rw [ZMod.ringChar_zmod_n]
      have := (h i i.property).2
      omega
  have h₂ (i : U) : ∑ x, u i x ^ 2 = i.val * g i := by
    dsimp [g]
    field_simp [(hi i).ne']
  let s := univ.filter fun i : U ↦ i.val ∈ a
  let t := univ.filter fun i : U ↦ i.val ∈ b
  have H := integerKernel_correlation (fun i : U ↦ i.val)
    (fun i j hij ↦ (hq i).coprime_iff_not_dvd.mpr fun hd ↦
      hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hq i) (hq j)).mp hd)))
    u g (fun i ↦ div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (hi i).le) h₁ h₂ ub s t X
  have aux (A : Finset ℕ) (hA : A ⊆ U) (n : ℕ) :
      integerKernel (fun i : U ↦ i.val) u (univ.filter fun i : U ↦ i.val ∈ A) n =
      ∏ q ∈ A, weight q n := by
    simp only [integerKernel, prod_filter]
    have e (i : U) : u i (n : ZMod i.val) = weight i n := by simp [weight, hq, u]
    simp_rw [e]
    rw [Finset.prod_coe_sort (f := fun i ↦ if i ∈ A then weight i n else 1), ← prod_filter]
    congr 1
    ext i
    exact mem_filter.trans ⟨And.right, fun hi ↦ ⟨hA hi, hi⟩⟩
  have ha := aux a Finset.subset_union_left
  have hb := aux b Finset.subset_union_right
  change ∀ n, integerKernel _ u s n = _ at ha
  change ∀ n, integerKernel _ u t n = _ at hb
  simp_rw [ha, hb] at H
  rw [Finset.prod_coe_sort (f := fun q : ℕ ↦ (q : ℝ))] at H
  apply H.trans (add_le_add_left _ _)
  split_ifs with hst hab hab
  · apply mul_le_of_le_one_right (by positivity)
    apply prod_le_one₀ (fun i _ ↦ div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (hi i).le)
    intro i _
    apply (div_le_one (hi i)).2
    calc
      _ ≤ ∑ x : ZMod i.val, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        nlinarith [abs_le.mp (ub i x), sq_abs (u i x), ub i x, sq_nonneg (1 - |u i x|),
          mul_nonneg (sub_nonneg.mpr (ub i x)) (by positivity : 0 ≤ 1 + |u i x|)]
      _ = _ := by simp [ZMod.card]
  · exfalso
    apply hab
    ext q
    by_cases hU : q ∈ U
    · have he := Finset.ext_iff.mp hst ⟨q,hU⟩
      simpa [s,t] using he
    · exact iff_of_false (fun ha ↦ hU (mem_union_left _ ha)) (fun hb ↦ hU (mem_union_right _ hb))
  · positivity
  · rfl

/-- A family of distinct squarefree products, each at most z, bounds the actual
number of prime moduli with no quadratic nonresidue up to y. -/
theorem exceptional_card_le {X y z : ℕ} (D : Finset (Finset ℕ)) (hD : D.Nonempty)
    (hpr : ∀ a ∈ D, ∀ q ∈ a, q.Prime ∧ q % 4 = 1 ∧ q ≤ y)
    (hz : ∀ a ∈ D, ∏ q ∈ a, q ≤ z) :
    ((exceptional X y).card : ℝ) ≤ X / (D.card : ℝ) + (z : ℝ)^2 := by
  classical
  have H := square_sieve_bound D (exceptional X y) X (fun a n ↦ ∏ q ∈ a, weight q n)
    (fun _ ↦ 1) ((z : ℝ)^2) (filter_subset ..) (by
      intro p hp a ha
      apply prod_eq_one
      intro q hq
      obtain ⟨hP,h4,hy⟩ := hpr a ha q hq
      let : Fact q.Prime := ⟨hP⟩
      have he := quadraticChar_eq_one_of_mem hp h4 hy
      unfold weight
      rw [dite_eq_left hP]
      change ((quadraticChar (ZMod q) (p : ZMod q) : ℤ) : ℝ) = 1
      exact_mod_cast he) (by
      intro a ha b hb
      have hc := correlation a b (fun q hq ↦ by
        rcases mem_union.mp hq with h | h
        · exact ⟨(hpr a ha q h).1,(hpr a ha q h).2.1⟩
        · exact ⟨(hpr b hb q h).1,(hpr b hb q h).2.1⟩) X
      simp only [mul_one]
      apply hc.trans (add_le_add_right _ _)
      rw [← Nat.cast_prod, ← Nat.cast_pow]
      exact_mod_cast (show (∏ q ∈ a ∪ b, q) ≤ z^2 by
        have H := prod_union_inter (s₁ := a) (s₂ := b) (f := id)
        simp only [id_eq] at H
        have hi : 0 < ∏ q ∈ a ∩ b, q := prod_pos fun q hq ↦ (hpr a ha q (mem_inter.mp hq).1).1.pos
        calc
          _ ≤ (∏ q ∈ a ∪ b, q) * ∏ q ∈ a ∩ b, q := Nat.le_mul_of_pos_right _ hi
          _ = _ := H
          _ ≤ z^2 := by rw [sq]; exact Nat.mul_le_mul (hz a ha) (hz b hb)))
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  have hc : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  field_simp [hc.ne']
  nlinarith only [H, hc, mul_pos hc hc, mul_self_nonneg (z : ℝ)]

/-- All products of r distinct auxiliary primes give a binomial denominator. -/
theorem exceptional_card_le_choose {X y r : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q % 4 = 1 ∧ q ≤ y) (hr : r ≤ Q.card) :
    ((exceptional X y).card : ℝ) ≤ X / (Q.card.choose r : ℝ) + (y : ℝ)^(2*r) := by
  classical
  have hD : (Q.powersetCard r).Nonempty := card_pos.mp (by
    rw [card_powersetCard]; exact Nat.choose_pos hr)
  have H := exceptional_card_le (X := X) (Q.powersetCard r) hD
    (fun a ha q hq ↦ hQ q ((mem_powersetCard.mp ha).1 hq))
    (z := y^r) (by
      intro a ha
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ha
      calc
        _ ≤ ∏ _q ∈ a, y := prod_le_prod fun q hq ↦ (hQ q (hsub hq)).2.2
        _ = _ := by simp [hcard])
  simpa [card_powersetCard, pow_mul, mul_comm 2 r] using H

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.exceptional_card_le
