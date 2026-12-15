/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorNoFourTargets
import research.PrimeXorParityBasics

/-! # Disjoint local sign polynomials on an unbiased source -/

open Finset Filter Topology MeasureTheory
open scoped symmDiff
namespace RokickiConstant.PrimeXor.LocalSigns
open GapWords DampedRace

abbrev Stream := ℕ → Bit

/-- A linear combination of nonconstant sign products supported within distance 4L. -/
inductive Row (L n : ℕ) : (Stream → ℝ) → Prop
  | zero : Row L n (fun _ ↦ 0)
  | atom (I : Finset ℕ) (hi : I.Nonempty)
      (hb : ∀ a ∈ I, a ≤ n+4*L ∧ n ≤ a+4*L) : Row L n (fun x ↦ character x I 0)
  | add {f g : Stream → ℝ} (hf : Row L n f) (hg : Row L n g) : Row L n (fun x ↦ f x+g x)
  | scale (r : ℝ) {f : Stream → ℝ} (hf : Row L n f) : Row L n (fun x ↦ r*f x)

variable {L n m : ℕ} {f g : Stream → ℝ}

theorem Row.sub (hf : Row L n f) (hg : Row L n g) : Row L n (fun x ↦ f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Row.div (hf : Row L n f) (r : ℝ) : Row L n (fun x ↦ f x/r) := by
  simpa only [div_eq_mul_inv,mul_comm] using hf.scale r⁻¹

theorem Row.sum {α : Type*} (T : Finset α) (F : α → Stream → ℝ)
    (hf : ∀ a ∈ T, Row L n (F a)) : Row L n (fun x ↦ ∑ a ∈ T, F a x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Row.zero (L:=L) (n:=n))
  | @insert a T ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Stream}

/-- Enough probabilistic data to integrate all finite sign products. -/
structure Fair (μ : Measure Ω) (X : Ω → Stream) : Prop where
  measurable : ∀ i, Measurable (fun ω ↦ sign (X ω i))
  mean : ∀ I : Finset ℕ, I.Nonempty → ∫ ω, character (X ω) I 0 ∂μ = 0

theorem Fair.character_measurable (h : Fair μ X) (I : Finset ℕ) (i : ℕ) :
    Measurable (fun ω ↦ character (X ω) I i) :=
  Finset.measurable_fun_prod _ fun j _ ↦ h.measurable (i+j)

theorem Row.measurable (hf : Row L n f) (h : Fair μ X) :
    Measurable (fun ω ↦ f (X ω)) := by
  induction hf with
  | zero => exact measurable_const
  | atom I _ _ => exact h.character_measurable I 0
  | add _ _ ih ig => exact ih.add ig
  | scale r _ ih => exact measurable_const.mul ih

theorem Row.bound (hf : Row L n f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  induction hf with
  | zero => exact ⟨0,fun _ ↦ abs_zero.le⟩
  | atom I _ _ => exact ⟨1,fun x ↦ (abs_character x I 0).le⟩
  | add _ _ ih ig =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ig
    exact ⟨C+D,fun x ↦ (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | scale r _ ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨|r| * C,fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)⟩

variable [IsProbabilityMeasure μ]

theorem Row.product (hf : Row L m f) (hg : Row L n g) (h : Fair μ X) :
    Integrable (fun ω ↦ f (X ω) * g (X ω)) μ := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine Integrable.of_bound ((hf.measurable h).mul (hg.measurable h)).aestronglyMeasurable
    (C*D) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (X ω)))

theorem Row.orthogonal (hf : Row L m f) (hg : Row L n g) (h : Fair μ X)
    (hlt : m+8*L < n) : ∫ ω, f (X ω)*g (X ω) ∂μ = 0 := by
  induction hf with
  | zero => simp
  | add ha hb ia ib =>
    simp only [add_mul,integral_add (ha.product hg h) (hb.product hg h),ia,ib,add_zero]
  | scale r _ ih => simp only [mul_assoc,integral_const_mul,ih,mul_zero]
  | atom I hi hb =>
    have hI : Row L m (fun x ↦ character x I 0) := .atom I hi hb
    induction hg with
    | zero => simp
    | add ha hb ia ib =>
      simp only [mul_add,integral_add (hI.product ha h) (hI.product hb h),ia,ib,add_zero]
    | scale r _ ih =>
      simp_rw [mul_left_comm (character _ I 0) r,integral_const_mul,ih,mul_zero]
    | atom J _ hj =>
      have hne : I ≠ J := by
        rintro rfl
        obtain ⟨a,ha⟩ := hi
        have := hb a ha
        have := hj a ha
        omega
      simp_rw [character_mul]
      exact h.mean _ (symmDiff_nonempty.mpr hne)

end RokickiConstant.PrimeXor.LocalSigns

#print axioms RokickiConstant.PrimeXor.LocalSigns.Row.orthogonal
