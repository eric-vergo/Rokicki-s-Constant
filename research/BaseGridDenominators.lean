/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BaseGridEscape

/-! # Quadratic-quality fractions embedded into integer-base grids -/

open Filter Real Topology
namespace RokickiConstant.Stammer

/-- Embed a rational on a multiple of its denominator. -/
theorem scaled_grid_of_dvd {B q n D : ℕ} (hq : 0<q) (hb : 0<B) (hD : 0<D)
    (hdiv : D ∣ q*B^n) (a : ℤ) : ∃ z : ℤ, (a:ℝ)/D = z/((q:ℝ)*(B:ℝ)^n) := by
  obtain ⟨m,hm⟩ := hdiv
  have he : (q:ℝ)*(B:ℝ)^n = D*(m:ℝ) := by exact_mod_cast hm
  refine ⟨a*(m:ℤ),?_⟩
  push_cast
  field_simp
  linear_combination (a:ℝ)*he

/-- At embedding depth n, the full reduced denominator must pass this prime-count test
to achieve quadratic accuracy. The bound is uniform over all divisors of the grid. -/
theorem eventually_den_sq_le_base_pow_primeCounting (hr : dyadicPrimeRunLaw) {B q : ℕ}
    (hb : 2≤B) (hq : 0<q) : ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ}, 0<D → D ∣ q*B^n → ∀ a : ℤ,
      |rokickiConstantBase B-(a:ℝ)/D| ≤ 1/(D:ℝ)^2 →
      (D:ℝ)^2 ≤ ((B:ℝ)-1)*(B:ℝ)^((2*oddPrime n).primeCounting) := by
  have hsize : 2*q ≤ B^(2*q) := (show 2*q < 2^(2*q) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left hb _)
  filter_upwards [eventually_base_grid_bound_primeCounting hr hb hq hsize (by omega)] with n he D hD hdiv a ha
  obtain ⟨z,hz⟩ := scaled_grid_of_dvd hq (by omega) hD hdiv a
  rw [hz] at ha
  have hshift := (he z).trans (mul_le_mul_of_nonneg_left ha (by exact_mod_cast (show 0≤(B:ℤ)-1 by omega)))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hshift
  exact hshift

/-- The shorter-window cluster premise replaces the prime-count exponent by n+n^β. -/
theorem eventually_den_sq_le_base_rpow_of_clusters {B q L : ℕ} (hb : 2≤B) (hq : 0<q)
    (hL : 0<L) (hsize : 2*q≤B^L) {θ β : ℝ} (hθ : 0≤θ) (hlt : θ<β)
    (ha : ThirdGrid.ClusterSizeAt L θ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ}, 0<D → D ∣ q*B^n → ∀ a : ℤ,
      |rokickiConstantBase B-(a:ℝ)/D| ≤ 1/(D:ℝ)^2 →
      (D:ℝ)^2 ≤ ((B:ℝ)-1)*(B:ℝ)^((n:ℝ)+(n:ℝ)^β) := by
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast (show 1≤B by omega)
  filter_upwards [eventually_two_runs_of_clusterSizeAt hL hθ hlt ha] with n hn D hD hd a hcon
  obtain ⟨s,t,hm,hz,ho⟩ := hn
  obtain ⟨z,he⟩ := scaled_grid_of_dvd hq (by omega) hD hd a
  rw [he] at hcon
  have h := (base_grid_bound_of_two_runs hb hq hsize hL hz ho z).trans
    (mul_le_mul_of_nonneg_left hcon (sub_nonneg.mpr hb'))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hb'))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hb' hm

/-- With a sublinear cluster-window exponent, no denominator occupying a fixed proportion
above half the embedding depth can give quadratic accuracy. -/
theorem eventually_exclude_above_half_depth {B q L : ℕ} (hb : 2≤B) (hq : 0<q)
    (hL : 0<L) (hsize : 2*q≤B^L) {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1)
    (ha : ThirdGrid.ClusterSizeAt L θ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ}, 0<D → D ∣ q*B^n →
      (B:ℝ)^((1+δ)*(n:ℝ)) ≤ (D:ℝ)^2 → ∀ a : ℤ,
      1/(D:ℝ)^2 < |rokickiConstantBase B-(a:ℝ)/D| := by
  let β := (θ+1)/2
  have hβ : θ < β := by dsimp [β]; linarith
  have hβ' : β < 1 := by dsimp [β]; linarith
  have hpow := ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ')).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have hh := hpow.eventually (gt_mem_nhds (by linarith : (0:ℝ)+0<δ))
  filter_upwards [hh,eventually_gt_atTop 0,
    eventually_den_sq_le_base_rpow_of_clusters hb hq hL hsize hθ hβ ha] with n hn hn0 hg D hD hd hbig a
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  change (n:ℝ)^(-(1-β)) + 1/n < δ at hn
  rw [neg_sub, rpow_sub hn', rpow_one, ← add_div,div_lt_iff₀ hn'] at hn
  have hb' : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have hr : ((B:ℝ)-1)*(B:ℝ)^((n:ℝ)+(n:ℝ)^β) < (B:ℝ)^((1+δ)*(n:ℝ)) := by
    calc
      _ ≤ (B:ℝ)^((n:ℝ)+(n:ℝ)^β+1) := by
        rw [rpow_add_one (by linarith : (B:ℝ) ≠ 0)]
        nlinarith [rpow_nonneg (Nat.cast_nonneg B : (0:ℝ)≤B) ((n:ℝ)+(n:ℝ)^β)]
      _ < _ := rpow_lt_rpow_of_exponent_lt hb' (by linarith)
  exact lt_of_not_ge (fun h ↦ (hr.trans_le hbig).not_ge (hg hD hd a h))

end RokickiConstant.Stammer
