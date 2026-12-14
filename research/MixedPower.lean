/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedHeight

/-! # Removing rational dependencies in a symmetric approximation -/

open Filter Finset Real
namespace RokickiConstant.MixedPower

variable {s S : Finset ℕ} {x : ℕ → ℤ} {i : ℕ} {ξ ε : ℝ}

private theorem inactive (A : ℕ → ℚ) (hi : i ∈ s) (hz : A i = 0) :
    form (s.erase i) A x = form s A x := by
  simpa [form, hz] using sum_erase_add _ (fun j ↦ (A j : ℝ) * x j) hi

private def eliminate (i : ℕ) (A b : ℕ → ℚ) (j : ℕ) := A j - A i / b i * b j

private theorem eliminate_form (A b : ℕ → ℚ) (hi : i ∈ s)
    (hb : b i ≠ 0) (he : form s b x = 0) :
    form (s.erase i) (eliminate i A b) x = form s A x := by
  rw [inactive _ hi (by unfold eliminate; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hb).symm)]
  unfold form eliminate
  push_cast
  simp_rw [sub_mul, mul_assoc]
  unfold form at he
  rw [sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero]

private theorem alg_form (hξ : IsAlgebraic ℚ ξ) (a b : ℚ) :
    IsAlgebraic ℚ (ξ * (b : ℝ) - a) := by
  have ha : IsIntegral ℚ (a:ℝ) := by exact isIntegral_algebraMap (x := a)
  have hb : IsIntegral ℚ (b:ℝ) := by exact isIntegral_algebraMap (x := b)
  exact ((hξ.isIntegral.mul hb).sub ha).isAlgebraic

private theorem form_ne (hξ : Irrational ξ) (a b : ℚ) (h : ¬ (a = 0 ∧ b = 0)) :
    ξ * (b : ℝ) - a ≠ 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha ↦ h ⟨ha,hb⟩
    simp [hb,ha]
  intro he
  apply hξ.ne_rat (a/b)
  rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hb)]
  exact sub_eq_zero.mp he

private theorem no_family (ht : oneFormSubspace) (hξ : Irrational ξ) (ha : IsAlgebraic ℚ ξ)
    (hS : ∀ p ∈ S, p.Prime) (hε : 0 < ε) (s : Finset ℕ) (A B : ℕ → ℚ) :
    ¬ ∃ᶠ D : ℕ in atTop, ∃ x, witness ξ ε S s A B D x := by
  induction s using Finset.strongInductionOn generalizing A B with
  | _ s ih =>
    intro hf
    have hs : s.Nonempty := by
      by_contra! hn
      obtain ⟨D,⟨x,_,_,_,hb,_⟩,hd⟩ := (hf.and_eventually (eventually_gt_atTop 0)).exists
      simp [hn,form] at hb
      exact (by exact_mod_cast hd : (0:ℝ) < D).ne hb
    by_cases hz : ∃ i ∈ s, A i = 0 ∧ B i = 0
    · obtain ⟨i,hi,h₁,h₂⟩ := hz
      apply ih _ (erase_ssubset hi) A B
      exact hf.mono fun _ ⟨x,hx⟩ ↦ ⟨x,hx.erase hi (inactive A hi h₁) (inactive B hi h₂)⟩
    have hp : ∃ᶠ D : ℕ in atTop, ∃ i ∈ s, ∃ x, witness ξ ε S s A B D x ∧
        ∀ j ∈ s, |(x j : ℝ)| ≤ |(x i : ℝ)| := by
      refine hf.mono ?_
      rintro D ⟨x,hx⟩
      obtain ⟨i,hi,hm⟩ := exists_max_image s (fun j ↦ |(x j:ℝ)|) hs
      exact ⟨i,hi,x,hx,hm⟩
    obtain ⟨i,hi,hh⟩ := (s.frequently_exists.mp hp)
    let η := min ε 1 / 2
    have hη : 0 < η := by unfold η; positivity
    have he : η < ε := by unfold η; linarith [min_le_left ε 1]
    have h₁ : η < 1 := by unfold η; linarith [min_le_right ε 1]
    obtain ⟨M₀,T,hfin,hmem,hsub⟩ := ht S hS s i hi (fun j ↦ ξ * (B j:ℝ) - A j)
      (fun j _ ↦ alg_form ha _ _) (form_ne hξ _ _ (fun h ↦ hz ⟨i,hi,h⟩)) η hη h₁
    have hd : ∃ᶠ D : ℕ in atTop, ∃ b ∈ T, ∃ x, witness ξ ε S s A B D x ∧
        form s b x = 0 := by
      refine (hh.and_eventually (eventually_subspace_bound A B S s ξ he h₁ M₀)).mono ?_
      rintro D ⟨⟨x,hx,hm⟩,hD⟩
      obtain ⟨hl,hu⟩ := hD x i hx hm
      have hne : ∀ j ∈ s, x j ≠ 0 := by obtain ⟨_,h,_⟩ := hx; exact h
      obtain ⟨b,hb,heq⟩ := hsub x hne hm hl hu
      exact ⟨b,hb,x,hx,heq⟩
    obtain ⟨b,hb,hf'⟩ := hfin.frequently_exists.mp hd
    obtain ⟨j,hj,hbj⟩ := hmem b hb
    apply ih _ (erase_ssubset hj) (eliminate j A b) (eliminate j B b)
    exact hf'.mono fun _ ⟨x,hx,heq⟩ ↦ ⟨x,hx.erase hj
      (eliminate_form A b hj hbj heq) (eliminate_form B b hj hbj heq)⟩

theorem transcendental_of_mixedApproximation (hξ : Irrational ξ) (ht : oneFormSubspace)
    (h : mixedApproximation ξ) : Transcendental ℚ ξ := by
  obtain ⟨S,hS,s,A,B,ε,hε,hf⟩ := h
  exact fun ha ↦ no_family ht hξ ha hS hε s A B hf

theorem mixedPowerLaw_proof : mixedPowerLaw :=
  transcendental_of_mixedApproximation irrational_rokickiConstant'

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedPowerLaw_proof
