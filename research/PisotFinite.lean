/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotTargets

/-! # Bounded Pisot remainders have finite range -/

open NumberField
namespace RokickiConstant.Pisot

variable {K : Type*} [Field K] [NumberField K] {α : Type} [Fintype α]
  {ι : K →+* ℝ} {β : K}

private theorem clear (x : K) (w : α → K) :
    ∃ d : K, d ≠ 0 ∧ IsIntegral ℤ (d*x) ∧ ∀ i, IsIntegral ℤ (d*w i) := by
  let f : Option α → K := fun i ↦ i.elim x w
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) f
  have h (i : Option α) : IsIntegral ℤ ((algebraMap (𝓞 K) K) d.val * f i) := by
    rw [← Algebra.smul_def]
    obtain ⟨a,ha⟩ := hd i
    rw [← ha]
    exact a.prop
  exact ⟨_, RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero d.prop),
    h none, fun i ↦ h (some i)⟩

private theorem bound (w : α → K) (s : ℕ → α) (t : ℕ → K)
    (ht : ∀ n, t (n+1) = β * t n - w (s n))
    (σ : K →+* ℂ) (hc : ‖σ β‖ < 1) :
    ∃ C : ℝ, ∀ n, ‖σ (t n)‖ ≤ C := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun a ↦ ‖σ (w a)‖).bddAbove
  let C := max ‖σ (t 0)‖ (B / (1 - ‖σ β‖))
  have hC : B ≤ C * (1 - ‖σ β‖) :=
    (div_le_iff₀ (by linarith : 0 < 1 - ‖σ β‖)).mp (le_max_right _ _)
  refine ⟨C,fun n ↦ ?_⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rw [ht, map_sub, map_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hw : ‖σ (w (s n))‖ ≤ B := hB (Set.mem_range_self (s n))
    linarith [mul_le_mul_of_nonneg_left ih (norm_nonneg (σ β))]

theorem finite_range (hb : contracts ι β) (w : α → K) (s : ℕ → α) (t : ℕ → K)
    (ht : ∀ n, t (n+1) = β * t n - w (s n))
    (hr : ∃ C : ℝ, ∀ n, ‖ι (t n)‖ ≤ C) : (Set.range t).Finite := by
  obtain ⟨d,hd,h₀,hw⟩ := clear (t 0) w
  have hi (n : ℕ) : IsIntegral ℤ (d*t n) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [ht, mul_sub, mul_left_comm d]
      exact (hb.1.mul ih).sub (hw _)
  have h (σ : K →+* ℂ) : ∃ C : ℝ, ∀ n, ‖σ (t n)‖ ≤ C := by
    by_cases he : σ = Complex.ofRealHom.comp ι
    · simpa [he] using hr
    exact bound w s t ht σ (hb.2.2 σ he)
  choose C hC using h
  obtain ⟨B,hB⟩ := (Set.finite_range fun σ : K →+* ℂ ↦ ‖σ d‖ * C σ).bddAbove
  apply Set.Finite.of_finite_image (f := fun a ↦ d*a) _ (mul_right_injective₀ hd).injOn
  apply (Embeddings.finite_of_norm_le K ℂ B).subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  refine ⟨hi n,fun σ ↦ ?_⟩
  rw [map_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC σ n) (norm_nonneg _)).trans
    (hB (Set.mem_range_self σ))

end RokickiConstant.Pisot
