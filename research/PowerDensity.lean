/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDensityTargets
import research.FiniteExcursion
import RokickiConstantPNT.DigitDensity

/-! # Two lower bounds from the ordinary fixed-modulus prime number theorem -/

open Filter Finset Real Topology
namespace RokickiConstant.MarkedMoments

private noncomputable def dyadicClass (X a : ℕ) : ℝ :=
  (#{p ∈ Ico X (2*X) | p.Prime ∧ p % 4 = a} : ℝ)

private theorem dyadic_class {a : ℕ} (ha : a = 1 ∨ a = 3) :
    Tendsto (fun X : ℕ ↦ dyadicClass X a * log X / X) atTop (𝓝 (1/2)) := by
  have hp := PNT.tendsto_classCount_mul_log_div (q := 4) (a := a)
    (by decide) (by rcases ha with rfl | rfl <;> decide) (by omega)
  rw [show Nat.totient 4 = 2 by decide] at hp
  have hd : Tendsto (fun X : ℕ ↦ 2*X) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  have h₀ : Tendsto (fun x : ℕ ↦ log 2 / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₁ := (hp.comp hd).const_mul 2
  have h₂ := (h₁.div ((tendsto_const_nhds (x := (1 : ℝ))).add h₀)
    (by norm_num)).sub hp
  norm_num at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hx
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := log_pos hx'
  have hl' : 0 < log 2 + log X := add_pos (log_pos (by norm_num)) hl
  have he : dyadicClass X a = (PNT.classCount 4 a (2*X) : ℝ) - PNT.classCount 4 a X := by
    simp only [dyadicClass, PNT.classCount, ← sum_boole]
    rw [sum_Ico_eq_sub _ (by omega)]
  rw [he, log_mul (by norm_num) (by positivity)]
  field_simp
  ring

private theorem centered_class (X : ℕ) (hx : 3 ≤ X) (m : ℝ) :
    centeredCount X (2*X) m = (1-m) * dyadicClass X 1 + (1+m) * dyadicClass X 3 := by
  unfold centeredCount dyadicClass
  simp only [← sum_boole, ← filter_filter, mul_sum, ← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · have ho := h.eq_two_or_odd.resolve_left (by have := (mem_Ico.mp hp).1; omega)
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hv | hv
    · simp [h, hv, ZMod.χ₄_nat_one_mod_four hv]
    · simp [h, hv, ZMod.χ₄_nat_three_mod_four hv]
  · simp [h]

private theorem centered_lower :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℝ, |m| ≤ 1 →
      3 * X / (4 * log X) ≤ centeredCount X (2*X) m := by
  filter_upwards [eventually_ge_atTop 3,
    (dyadic_class (a := 1) (Or.inl rfl)).eventually_const_le (by norm_num : (3:ℝ)/8 < 1/2),
    (dyadic_class (a := 3) (Or.inr rfl)).eventually_const_le (by norm_num : (3:ℝ)/8 < 1/2)]
    with X hx h₁ h₃ m hm
  have hx' : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hl := log_pos hx'
  rw [le_div_iff₀ (by positivity)] at h₁ h₃
  rw [centered_class X hx m, div_le_iff₀ (by positivity)]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hm
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hhi),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 + m by linarith)]

private theorem primeMass_count (X : ℕ) :
    centeredCount X (2*X) 0 ≤ 2 * X * primeMass X + 1 := by
  let s := (Ico X (2*X)).filter Nat.Prime
  have he : centeredCount X (2*X) 0 = (s.card : ℝ) := by simp [centeredCount, s]
  have hsub : s ⊆ insert X (testPrimes X) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    rw [mem_insert]
    have hx := mem_Ico.mp hi
    exact or_iff_not_imp_left.mpr fun hn ↦ mem_filter.mpr ⟨mem_Ioc.mpr (by omega), hp⟩
  have hk := (card_le_card hsub).trans (card_insert_le _ _)
  rw [he]
  exact le_trans (by exact_mod_cast hk : (s.card : ℝ) ≤ #(testPrimes X) + (1 : ℝ))
    (add_le_add (testPrimes_mass X) le_rfl)

theorem powerDensityLaw_proof : powerDensityLaw := by
  have ht : Tendsto (fun X : ℕ ↦ log X / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop 1
        (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [centered_lower, eventually_ge_atTop 2,
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with X hc hx hu
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := log_pos hx'
  rw [div_le_iff₀ (by positivity)] at hu
  constructor
  · have hn := (hc 0 (by norm_num)).trans (primeMass_count X)
    rw [div_le_iff₀ (by positivity)] at hn ⊢
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X by positivity)
    linarith
  · intro m hm
    refine le_trans ?_ (hc m hm)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.powerDensityLaw_proof
