/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMajor

/-! # Counting each common-modulus decomposition once -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

private abbrev Input := Σ _ : ℕ × ℕ, ℕ
private abbrev Output := (ℕ × ℕ) × ℕ × ℕ

private def parts (w : Input) : Output :=
  let t := w.2
  let u := w.1.1/t
  let v := w.1.2/t
  let z := u.gcd v
  ((t,u/z),v/z,z)

private def restore (w : Output) : Input :=
  let ((t,x),y,z) := w
  ⟨(x*z*t,y*z*t),t⟩

private def input (R : ℕ) :=
  (squarefreeRange R ×ˢ squarefreeRange R).sigma fun w ↦ (w.1.gcd w.2).divisors

private theorem components {R r s t : ℕ} (h : (⟨(r,s),t⟩ : Input) ∈ input R) :
    r ∈ squarefreeRange R ∧ s ∈ squarefreeRange R ∧ t ∣ r ∧ t ∣ s ∧ 0 < t := by
  obtain ⟨hrs,ht⟩ := mem_sigma.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  obtain ⟨hd,he⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors ht)
  exact ⟨hr,hs,hd,he,Nat.pos_of_mem_divisors ht⟩

private theorem restored {R : ℕ} (w : Input) (hw : w ∈ input R) : restore (parts w) = w := by
  obtain ⟨⟨r,s⟩,t⟩ := w
  obtain ⟨_,_,hd,he,_⟩ := components hw
  simp only [parts,restore,Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..),Nat.div_mul_cancel hd,Nat.div_mul_cancel he]

private theorem bounded_parts {R : ℕ} (w : Input) (hw : w ∈ input R) :
    parts w ∈ (Ioc 0 R ×ˢ Ioc 0 R) ×ˢ (Ioc 0 R ×ˢ Ioc 0 R) := by
  obtain ⟨⟨r,s⟩,t⟩ := w
  obtain ⟨hr,hs,hd,he,ht⟩ := components hw
  have h₁ := (mem_filter.mp hr).1
  have h₂ := (mem_filter.mp hs).1
  have sub (a b : ℕ) (ha : a ∈ Ioc 0 R) (hb : b ∣ a) : b ∈ Ioc 0 R := by
    obtain ⟨ha,hu⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hb ha,(Nat.le_of_dvd ha hb).trans hu⟩
  have hu := sub _ _ h₁ (Nat.div_dvd_of_dvd hd)
  have hv := sub _ _ h₂ (Nat.div_dvd_of_dvd he)
  exact mem_product.mpr ⟨mem_product.mpr ⟨sub _ _ h₁ hd,
    sub _ _ hu (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))⟩,mem_product.mpr
      ⟨sub _ _ hv (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)),sub _ _ hu (Nat.gcd_dvd_left ..)⟩⟩

theorem separate (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (W X Y Z : ℕ → ℝ)
    (hw : ∀ t, 0 ≤ W t) (hx : ∀ x, 0 ≤ X x) (hy : ∀ y, 0 ≤ Y y) (hz : ∀ z, 0 ≤ Z z)
    (hf : ∀ t u v, Squarefree t → Squarefree u → Squarefree v →
      f t u v ≤ W t * X (u/u.gcd v) * Y (v/u.gcd v) * Z (u.gcd v)) :
    ∑ r ∈ squarefreeRange R, ∑ s ∈ squarefreeRange R,
        ∑ t ∈ (r.gcd s).divisors, f t (r/t) (s/t) ≤
      (∑ t ∈ Ioc 0 R, W t) * (∑ x ∈ Ioc 0 R, X x) *
        (∑ y ∈ Ioc 0 R, Y y) * (∑ z ∈ Ioc 0 R, Z z) := by
  rw [← sum_product',sum_sigma' (σ := fun _ ↦ ℕ),mul_assoc _ (∑ y ∈ Ioc 0 R, Y y),
    sum_mul_sum,sum_mul_sum (s := Ioc 0 R) (f := Y),← sum_product',← sum_product',
    sum_mul_sum,← sum_product']
  refine sum_injection parts bounded_parts ?_ ?_ ?_
  · intro a ha b hb he
    exact (restored a ha).symm.trans ((congrArg restore he).trans (restored b hb))
  · rintro ⟨⟨t,x⟩,y,z⟩ _
    exact mul_nonneg (mul_nonneg (hw t) (hx x)) (mul_nonneg (hy y) (hz z))
  · rintro ⟨⟨r,s⟩,t⟩ h
    obtain ⟨hr,hs,hd,he,_⟩ := components h
    have h₁ := (mem_filter.mp hr).2
    have h₂ := (mem_filter.mp hs).2
    exact (hf _ _ _ (squarefree_dvd h₁ hd) (squarefree_dvd h₁ (Nat.div_dvd_of_dvd hd))
      (squarefree_dvd h₂ (Nat.div_dvd_of_dvd he))).trans_eq (mul_assoc _ _ _)

end RokickiConstant.MarkedMoments.Lag
