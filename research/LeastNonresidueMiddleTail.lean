/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueHighTail

/-! # First-moment control between a logarithmic threshold and the ninth root -/

open Finset Real Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve

/-- Unnormalized first moment restricted to L < ℓ(P) ≤ U. -/
noncomputable def middleSum (X L U : ℕ) : ℝ :=
  ∑ p ∈ (exceptional X L).filter (fun p ↦ leastNonresidue p ≤ U), (leastNonresidue p : ℝ)

private theorem layer_bound (X L U : ℕ) : middleSum X L U ≤
    L*((exceptional X L).card : ℝ) + ∑ y ∈ Ico L U, ((exceptional X y).card : ℝ) := by
  let S := (exceptional X L).filter (fun p ↦ leastNonresidue p ≤ U)
  let J := Ico L U
  have h (p : ℕ) (hp : p ∈ S) : (leastNonresidue p : ℝ) =
      L + ∑ y ∈ J, (if y < leastNonresidue p then (1 : ℝ) else 0) := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨_,_,_,hl⟩ := mem_filter.mp h₁
    have he : J.filter (fun y ↦ y < leastNonresidue p) = Ico L (leastNonresidue p) := by
      ext y
      simp only [J,mem_filter,mem_Ico]
      omega
    rw [sum_boole,he,Nat.card_Ico,Nat.cast_sub hl.le]
    ring
  have hcount (y : ℕ) (hy : y ∈ J) :
      ∑ p ∈ S, (if y < leastNonresidue p then (1 : ℝ) else 0) ≤ ((exceptional X y).card : ℝ) := by
    rw [sum_boole]
    apply Nat.cast_le.mpr (card_le_card _)
    intro p hp
    obtain ⟨hS,hp⟩ := mem_filter.mp hp
    obtain ⟨hx,hP,ho,_⟩ := mem_filter.mp (mem_filter.mp hS).1
    exact mem_filter.mpr ⟨hx,hP,ho,hp⟩
  unfold middleSum
  change (∑ p ∈ S, _) ≤ _
  rw [sum_congr rfl h,sum_add_distrib,sum_comm (s := S) (t := J)]
  simp only [sum_const,nsmul_eq_mul]
  have hS : S.card ≤ (exceptional X L).card := card_le_card (filter_subset _ _)
  exact add_le_add (by rw [mul_comm]; gcongr) (sum_le_sum hcount)

private theorem invSq_sum_le {L U : ℕ} (hL : 0 < L) :
    ∑ y ∈ Ico L U, 1/(y:ℝ)^2 ≤ 2/(L:ℝ) := by
  by_cases h : L ≤ U
  · have stronger (V : ℕ) (hv : L ≤ V) :
        ∑ y ∈ Ico L V, 1/(y:ℝ)^2 ≤ 2/(L:ℝ) - 2/(V:ℝ) := by
      induction V, hv using Nat.le_induction with
      | base => simp
      | succ k hk hyp =>
        rw [sum_Ico_succ_top hk,Nat.cast_add,Nat.cast_one]
        have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hk₀ : 0 < (k:ℝ) := by linarith
        have hs : 1/(k:ℝ)^2 ≤ 2/k - 2/(k+1:ℝ) := by field_simp; nlinarith
        linarith
    exact (stronger U h).trans (sub_le_self _ (by positivity))
  · rw [Ico_eq_empty_of_le (by omega : U ≤ L),sum_empty]
    positivity

/-- A finite bound uniform in both the upper threshold and the modulus cutoff. -/
theorem eventually_middleSum_le : ∀ᶠ L : ℕ in atTop, ∀ X U : ℕ, L ≤ U →
    middleSum X L U ≤ 9216*X/(L*sqrt L) + 2*(U:ℝ)^7 := by
  have hlog : ∀ᶠ y : ℕ in atTop, (log y)^3 ≤ sqrt y := by
    have H := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/2)).bound
      (by norm_num : (0:ℝ) < 1)).filter_mono tendsto_natCast_atTop_atTop
    filter_upwards [H,eventually_ge_atTop 1] with y hy h1
    have h := Real.log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ y)
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg (Nat.cast_nonneg y), h] using hy
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hlog.and (eventually_exceptional_card_le 3))
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop 1] with L hLY hL X U hLU
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let K : ℝ := 3072*X/sqrt L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc (y : ℕ) (hy : L ≤ y) :
      ((exceptional X y).card : ℝ) ≤ K*(1/(y:ℝ)^2) + (y:ℝ)^6 := by
    obtain ⟨hg,hb⟩ := hY y (hLY.trans hy)
    apply (hb X).trans (add_le_add_left _ _)
    have hy0 : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hs := sqrt_le_sqrt (by exact_mod_cast hy : (L:ℝ) ≤ y)
    have hh := (mul_le_mul_of_nonneg_left hg (sqrt_nonneg L)).trans
      ((mul_le_mul_of_nonneg_right hs (sqrt_nonneg y)).trans_eq (Real.mul_self_sqrt hy0.le))
    dsimp [K]
    norm_num [Nat.factorial]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3072 * (X:ℝ))]
  have hbound := (layer_bound X L U).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hc L le_rfl) hL0.le)
    (sum_le_sum fun y (hy : y ∈ Ico L U) ↦ hc y (mem_Ico.mp hy).1))
  rw [sum_add_distrib,← mul_sum] at hbound
  have hpow : ∑ y ∈ Ico L U, (y:ℝ)^6 ≤ (U:ℝ)^7 := by
    calc
      _ ≤ ∑ _y ∈ Ico L U, (U:ℝ)^6 := sum_le_sum fun y hy ↦ by
        gcongr
        exact (mem_Ico.mp hy).2.le
      _ = ((U-L:ℕ):ℝ) * (U:ℝ)^6 := by simp
      _ ≤ (U:ℝ) * (U:ℝ)^6 := by gcongr; exact Nat.sub_le _ _
      _ = _ := by ring
  have hinv := mul_le_mul_of_nonneg_left (invSq_sum_le (U := U) (by omega : 0<L)) hK
  have hpow' : (L:ℝ)*(L:ℝ)^6 ≤ (U:ℝ)^7 := by
    rw [show (L:ℝ)*(L:ℝ)^6 = (L:ℝ)^7 by ring]; gcongr
  have hmain : (L:ℝ)*(K*(1/(L:ℝ)^2)) + K*(2/L) = 9216*X/(L*sqrt L) := by
    dsimp [K]
    field_simp
    ring
  linarith only [hbound,hpow,hinv,hpow',hmain]

/-- For any growing start at least a fixed positive multiple of log X, the
middle interval up to the ninth root contributes o(X/log X). -/
theorem tendsto_middle_tail (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) {C : ℝ}
    (hC : 0 ≤ C) (hlog : ∀ᶠ X : ℕ in atTop, log X ≤ C*L X) :
    Tendsto (fun X : ℕ ↦ middleSum X (L X) (Nat.nthRoot 9 X)*log X/X) atTop (𝓝 0) := by
  let m := Nat.nthRoot 9
  have hm : Tendsto m atTop atTop := tendsto_atTop.mpr fun b ↦ by
    filter_upwards [eventually_ge_atTop (b^9)] with X hX
    exact (Nat.le_nthRoot_iff (by decide : 9 ≠ 0)).2 hX
  have hl₁ := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)).inv_tendsto_atTop
  have hl₂ : Tendsto (fun y : ℝ ↦ log y/y^2) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 2)).tendsto_div_nhds_zero
  have hlim := (hl₁.const_mul (9216*C)).add
    ((hl₂.comp (tendsto_natCast_atTop_atTop.comp hm)).const_mul 36)
  simp only [mul_zero,add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have hs : 0 ≤ middleSum X (L X) (m X) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg hs (log_nonneg (by exact_mod_cast hx))) (Nat.cast_nonneg _)
  · filter_upwards [hL.eventually eventually_middleSum_le,hlog,hL.eventually_ge_atTop 1,
      hm.eventually_ge_atTop 2,eventually_ge_atTop 2] with X hB hg hl hm' hx
    let U := m X
    have hu : 2 ≤ U := hm'
    have hu' : 0 < (U:ℝ) := by exact_mod_cast (show 0<U by omega)
    have hl' : 0 < (L X:ℝ) := by exact_mod_cast hl
    have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
    have hx₁ : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1≤X by omega))
    have hu₁ : 0 ≤ log U := log_nonneg (by exact_mod_cast (show 1≤U by omega))
    change _ ≤ 9216*C*(sqrt (L X))⁻¹ + 36*(log U/(U:ℝ)^2)
    by_cases hLU : L X ≤ U
    · have h₁ : (U:ℝ)^9 ≤ X := by exact_mod_cast (Nat.pow_nthRoot_le (a := X) (.inl (by decide : 9 ≠ 0)))
      have h₂ : (X:ℝ) ≤ ((U:ℝ)^2)^9 := by
        have hU : U+1 ≤ U^2 := by nlinarith
        exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 9 ≠ 0) X).le.trans (Nat.pow_le_pow_left hU _)
      have hlg := Real.log_le_log hx' h₂
      simp only [Real.log_pow] at hlg
      norm_num at hlg
      apply (div_le_iff₀ hx').2
      calc
        _ ≤ (9216*X/(L X*sqrt (L X)) + 2*(U:ℝ)^7)*log X :=
          mul_le_mul_of_nonneg_right (hB X U hLU) hx₁
        _ ≤ (9216*X/(L X*sqrt (L X)))*(C*L X) + (2*(U:ℝ)^7)*(18*log U) := by
          rw [add_mul]
          gcongr; linarith
        _ = (9216*C*(sqrt (L X))⁻¹)*(X:ℝ) + (36*(log U/(U:ℝ)^2))*(U:ℝ)^9 := by
          field_simp
          ring
        _ ≤ _ := by rw [add_mul]; gcongr
    · have he : middleSum X (L X) U = 0 := by
        unfold middleSum
        apply sum_eq_zero
        intro p hp
        obtain ⟨h,h'⟩ := mem_filter.mp hp
        have := (mem_filter.mp h).2.2.2
        omega
      change middleSum X (L X) U * _ / _ ≤ _
      rw [he,zero_mul,zero_div]
      positivity

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.tendsto_middle_tail
