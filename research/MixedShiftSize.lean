/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedJointTargets

/-! # Excluding exponential cancellation between the two multipliers -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

private theorem unit_gap (h : oneFormSubspace) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → M ≤ N → M.Coprime N →
      outside {2,3} M = 1 → outside {2,3} N = 1 →
      (N:ℝ)^(1/2:ℝ) ≤ |(M:ℝ) - N| := by
  let L : ℕ → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hL (i : ℕ) : IsAlgebraic ℚ (L i) := by
    unfold L
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  obtain ⟨C,T,hT,hnz,ht⟩ := h {2,3} (by simp [Nat.prime_two,Nat.prime_three])
    {0,1} 1 (by simp) L (fun i _ ↦ hL i) (by simp [L]) (1/2) (by norm_num) (by norm_num)
  obtain ⟨B,hB⟩ := (hT.image fun b ↦ (-(b 1) / b 0).den).bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C,
    eventually_gt_atTop B] with N hN hn M hm hmn hc he hf
  by_contra! hs
  let x : ℕ → ℤ := fun i ↦ if i = 0 then M else N
  have hn₀ : 0 < N := hm.trans_le hmn
  obtain ⟨b,hb,hform⟩ := ht x (by simp [x,hm.ne',hn₀.ne'])
    (by simp [x,abs_of_nonneg,hmn]) (by simpa [x] using hN) (by
      rw [show (1:ℝ)-1/2=1/2 by norm_num]
      simpa [L,x,he,hf,sub_eq_add_neg] using hs.le)
  have hh : b 0 * (M:ℚ) + b 1 * N = 0 := by
    simp [x,form] at hform
    exact_mod_cast hform
  have hb₀ : b 0 ≠ 0 := by
    intro hz
    have hz' : b 1 = 0 := by simpa [hz,hn₀.ne'] using hh
    simpa [hz,hz'] using hnz b hb
  have heq : -(b 1) / b 0 = (M:ℚ) / N := by
    rw [div_eq_div_iff hb₀ (by positivity)]
    linarith
  have hden := Rat.den_div_eq_of_coprime (a := (M:ℤ)) (b := (N:ℤ))
    (by positivity) (by simpa using hc)
  have hbound : ((M:ℚ) / N).den ≤ B := hB ⟨b,hb,congrArg Rat.den heq⟩
  push_cast at hden
  omega

theorem jointSize_of_subspace (h : oneFormSubspace) : jointSizeLaw := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (unit_gap h)
  filter_upwards [eventually_ge_atTop N] with H hH n m hh
  have hc : (2^n).Coprime (3^m) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have h₂ : outside {2,3} ((2^n:ℕ):ℤ) = 1 := by
    by_cases h₀ : n = 0
    · simp [outside,h₀]
    simp [outside,Nat.primeFactors_pow 2 h₀,Nat.prime_two]
  have h₃ : outside {2,3} ((3^m:ℕ):ℤ) = 1 := by
    by_cases h₀ : m = 0
    · simp [outside,h₀]
    simp [outside,Nat.primeFactors_pow 3 h₀,Nat.prime_three]
  have hp : (2:ℕ)^H ≤ max (2^n) (3^m) := by
    rcases le_max_iff.mp hh with hn|hm
    · exact le_max_of_le_left (Nat.pow_le_pow_right (by decide) hn)
    · exact le_max_of_le_right ((Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans
        (Nat.pow_le_pow_left (by decide) m))
  have hl := (hH.trans (Nat.lt_two_pow_self (n := H)).le).trans hp
  rw [show (H:ℝ)/2 = H*(1/2:ℝ) by ring, rpow_natCast_mul (by norm_num)]
  refine (rpow_le_rpow (by positivity) (show (2:ℝ)^H ≤ ↑(max (2^n) (3^m) : ℕ) by
    exact_mod_cast hp) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rcases le_total (2^n : ℕ) (3^m) with he|he
  · rw [max_eq_right he] at hl ⊢
    simpa using hN _ hl _ (by positivity) he hc h₂ h₃
  · rw [max_eq_left he] at hl ⊢
    rw [abs_sub_comm]
    simpa using hN _ hl _ (by positivity) he hc.symm h₃ h₂

theorem shiftSize_of_subspace (h : oneFormSubspace) : shiftSizeLaw := by
  filter_upwards [jointSize_of_subspace h] with n hn m
  exact hn n m (le_max_left _ _)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.jointSize_of_subspace
#print axioms RokickiConstant.MixedPower.shiftSize_of_subspace
