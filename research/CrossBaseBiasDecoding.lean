/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasSeparation
import RokickiConstant.General.OddPeriodApproximation

/-! # Single-value decoding of the original prime digits after a finite seed -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

private theorem eventually_pow_le_scaled {x y c : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, x^n ≤ c*y^n := by
  have h := (isLittleO_pow_pow_of_lt_left hx hxy).bound hc
  simpa [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy.le)] using h

/-- Subexponential dyadic approximation losses allow a separate geometric precision
budget for both the observed bias and the uncertain sparse reading. -/
theorem biasPrecision_from_three_of_dyadic_lower
    (hρ : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ a : ℤ,
      (1/2 : ℝ)^((1+δ)*m) < |rokickiConstant - a/2^m|) {b : ℕ} (hb : 3 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, ∀ N ≥ S, ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) → (∀ j < S, d j = rokickiDigit j) →
      |streamBias b d - distinctFailureBias b| ≤ (1/2 : ℝ)^((1+ε)*N) →
      ∀ j < N, d j = rokickiDigit j := by
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ₁ : δ ≤ 1/2 := min_le_right _ _
  let s := (1/2 : ℝ)^(1+δ)
  let t := (1/2 : ℝ)^(1+ε)
  have hs : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hts : t < s := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
  have ht₁ : t ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hbs : 1 / (b : ℝ) < s := by
    have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
    calc
      _ ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hb'
      _ < (1/2 : ℝ)^((1:ℝ)+1/2) := by
        have H : ((1/2 : ℝ)^((1:ℝ)+1/2))^2 = 1/8 := by
          rw [← Real.rpow_mul_natCast (by norm_num)]
          norm_num
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) ((1:ℝ)+1/2)]
      _ ≤ s := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (((hρ δ hδ).and
    (eventually_pow_le_scaled ht.le hts (show 0 < s/2 by positivity))).and
    (eventually_pow_le_scaled (by positivity) hbs (show 0 < s/(b:ℝ) by positivity)))
  refine ⟨S, ?_⟩
  intro N hN d hd hpre hclose j hj
  by_contra hne
  have hex : ∃ i, d i ≠ rokickiDigit i := ⟨j,hne⟩
  let m := Nat.find hex
  have hm : d m ≠ rokickiDigit m := Nat.find_spec hex
  have hprev (i) (hi : i < m) : d i = rokickiDigit i := not_not.mp (Nat.find_min hex hi)
  have hmj : m ≤ j := Nat.find_min' hex hne
  have hSm : S ≤ m := le_of_not_gt fun hlt ↦ hm (hpre m hlt)
  obtain ⟨a,ha⟩ := dyadic_error_le_bias_error hb hd hprev hm
  have hlow := (hS (m+1) (by omega)).1.1 a
  have he (v : ℝ) (n : ℕ) : (1/2 : ℝ)^((1+v)*n) = ((1/2 : ℝ)^(1+v))^n :=
    Real.rpow_mul_natCast (by norm_num) _ _
  rw [he] at hlow hclose
  change s^(m+1) < _ at hlow
  change _ ≤ t^N at hclose
  have hmclose := hclose.trans (pow_le_pow_of_le_one ht.le ht₁ (by omega : m ≤ N))
  have h₁ := (hS m hSm).1.2
  have h₂ := (hS m hSm).2
  have hbpos : 0 < (b:ℝ) := by positivity
  have h₂' : (b:ℝ)/2 * (1/(b:ℝ))^m ≤ s/2 * s^m := by
    calc
      _ ≤ (b:ℝ)/2 * (s/b * s^m) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by field_simp
  rw [pow_succ] at hlow
  linarith

/-- The staged radix-four-and-higher precision law follows from the sharper radix-three bound. -/
theorem biasPrecisionLaw_of_dyadic_lower
    (hρ : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ a : ℤ,
      (1/2 : ℝ)^((1+δ)*m) < |rokickiConstant - a/2^m|) : biasPrecisionLaw :=
  fun _ hb _ hε ↦ biasPrecision_from_three_of_dyadic_lower hρ (by omega) hε

/-- Exact recovery after a seed follows by using any positive precision allowance. -/
theorem biasSeedUniqueness_of_precision (h : biasPrecisionLaw) : biasSeedUniqueness := by
  intro b hb
  obtain ⟨S,hS⟩ := h b hb 1 (by norm_num)
  refine ⟨S, fun d hd hp he ↦ ?_⟩
  funext j
  exact hS (max S (j+1)) (le_max_left _ _) d hd hp
    (by rw [he,sub_self,abs_zero]; positivity) j (lt_max_of_lt_right (by omega))

/-- Rational measurement intervals of sufficient width certify a prefix for every
binary candidate with the seed, without assigning a range to untested primes. -/
theorem same_prefix_of_bias_interval (h : biasPrecisionLaw) {b : ℕ} (hb : 4 ≤ b)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : ℕ, ∀ N ≥ S, ∀ L U : ℚ,
    (U : ℝ) - L ≤ (1/2 : ℝ)^((1+ε)*N) → distinctFailureBias b ∈ Set.Icc (L:ℝ) U →
    ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) → (∀ j < S, d j = rokickiDigit j) →
      streamBias b d ∈ Set.Icc (L:ℝ) U → ∀ j < N, d j = rokickiDigit j := by
  obtain ⟨S,hS⟩ := h b hb ε hε
  refine ⟨S, fun N hN L U hLU hρ d hd hp hD ↦ hS N hN d hd hp ?_⟩
  exact (abs_le.mpr ⟨by linarith [hρ.2,hD.1], by linarith [hρ.1,hD.2]⟩).trans hLU

end RokickiConstant.CrossBase
