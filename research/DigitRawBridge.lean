/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitRawMeans
import research.DigitMomentDescent
import research.DigitTurnLimit
import research.DigitTurnShift
import research.DigitRawTargets

/-! # Reading raw products as normalized moments of binary symbols -/

open Filter Topology Finset
namespace RokickiConstant.Angular
open GapWords DampedRace

theorem raw_bounds (x : ℕ → Bit) (n : ℕ) : rawBit x n ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨by unfold rawBit; positivity,
    by unfold rawBit; exact_mod_cast (show (x n).val ≤ 1 from Nat.le_of_lt_succ (x n).val_lt)⟩

theorem raw_sign (x : ℕ → Bit) (n : ℕ) : sign (x n) = 1 - 2 * rawBit x n := by
  have he : x n = 0 ∨ x n = 1 := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) _
  unfold rawBit
  rcases he with h|h
  · rw [h, ZMod.val_zero]
    norm_num [sign]
  · rw [h, ZMod.val_one]
    norm_num [sign]

theorem twice_bounds (x : ℕ → Bit) (n : ℕ) : 2 * rawBit x n ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨hl,hu⟩ := raw_bounds x n
  exact ⟨by positivity,by linarith⟩

theorem raw_product_iff (x : ℕ → Bit) {J : Finset ℕ} (hj : 0 ∈ J) :
    Tendsto (productMode (weightedSeries (rawBit x)) J) (𝓝[<] 1) (𝓝 ((1/2:ℂ)^J.card)) ↔
    productMean (fun i ↦ 2*rawBit x i) J 1 := by
  rw [scale_mean]
  have ha (i : ℕ) : |rawBit x i| ≤ 1 := by
    rw [abs_of_nonneg (raw_bounds x i).1]
    exact (raw_bounds x i).2
  have hb (n : ℕ) : |(∏ j ∈ J, rawBit x (n+j)) - (1/2)^J.card| ≤ 1 := by
    have hh : 0 ≤ ∏ j ∈ J, rawBit x (n+j) := prod_nonneg fun _ _ ↦ (raw_bounds x _).1
    have hh' : (∏ j ∈ J, rawBit x (n+j)) ≤ 1 :=
      prod_le_one₀ (fun _ _ ↦ (raw_bounds x _).1) (fun _ _ ↦ (raw_bounds x _).2)
    have hp : (1/2:ℝ)^J.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq : 0 ≤ (1/2:ℝ)^J.card := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using turnLimitLaw_proof _ ha J hj _ hb

theorem rawOrder_iff (x : ℕ → Bit) {m : ℕ} (hm : 0 < m) :
    rawOrder (weightedSeries (rawBit x)) m ↔ Raw.moment (fun i ↦ 2 * rawBit x i) m := by
  constructor
  · intro h J hJ
    apply include_translates (a := fun i ↦ 2 * rawBit x i) (card_pos.mp (hJ.symm ▸ hm))
    intro I hi hc
    apply (raw_product_iff x hi).mp
    rw [hc,hJ]
    exact h I hi (hc.trans hJ)
  · intro h J hj hc
    subst m
    exact (raw_product_iff x hj).mpr (h J rfl)

theorem raw_of_bias {x : ℕ → Bit} {J : Finset ℕ}
    (h : ∀ I ⊆ J, I.Nonempty → Tendsto (bias x I) atTop (𝓝 0)) :
    productMean (fun i ↦ 2 * rawBit x i) J 1 := by
  have ht (I : Finset ℕ) (hi : I ⊆ J) :
      productMean (fun n ↦ sign (x n)) I ((0:ℝ)^I.card) := by
    by_cases hh : I = ∅
    · simpa [hh] using mean_empty (fun n ↦ sign (x n))
    have hn := nonempty_iff_ne_empty.mpr hh
    rw [zero_pow (card_pos.mpr hn).ne']
    exact h I hi hn
  simpa only [raw_sign,sub_sub_cancel,sub_zero,one_pow] using complement_mean ht

theorem normal_of_raw {x : ℕ → Bit} (h : ∀ j, Raw.moment (fun i ↦ 2 * rawBit x i) j) :
    Normal x := by
  rw [normal_iff_bias]
  intro J hj
  have ht (I : Finset ℕ) (_ : I ⊆ J) :
      productMean (fun i ↦ 2 * rawBit x i) I (1^I.card) := by
    rw [one_pow]
    exact h _ I rfl
  have he := complement_mean ht
  rw [sub_self,zero_pow (card_pos.mpr hj).ne'] at he
  change productMean (fun i ↦ sign (x i)) J 0
  simpa only [raw_sign] using he

end RokickiConstant.Angular
