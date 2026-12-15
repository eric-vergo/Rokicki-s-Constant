/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModGrid

/-! # An aligned dyadic divisor at an arbitrary late cutoff -/

open Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod

lemma exponent_gap {a : ℕ → ℕ} (hd : ∀ i, a (i+1) ≤ a i+1) {i j : ℕ} (h : i ≤ j) :
    a j ≤ a i+(j-i) := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ n hn ih => have := hd n; omega

lemma common_divisor {a : ℕ → ℕ} (ha : Monotone a) (hd : ∀ i, a (i+1) ≤ a i+1)
    {m n : ℕ} (hm : m ≤ n) :
    ∃ q : ℕ, 0 < q ∧ q ∣ 2^(n-m) ∧
      (∀ i, m ≤ i → i < n → q ∣ binaryGrid a i * 2^(n-1-i)) ∧
      (∀ i ≥ n, q ∣ binaryGrid a i) ∧ binaryGrid a n ≤ 2^(a m+1)*q := by
  refine ⟨2^(a n-(a m+1)),by positivity,pow_dvd_pow _ ?_,?_,?_,?_⟩
  · have := exponent_gap hd hm; omega
  · intro i _ hi
    unfold binaryGrid
    rw [← pow_add]
    apply pow_dvd_pow
    have := exponent_gap hd hi.le
    omega
  · intro i hi
    exact pow_dvd_pow _ ((Nat.sub_le ..).trans (ha hi))
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma late_grid {a : ℕ → ℕ} (ha : Monotone a) (hd : ∀ i, a (i+1) ≤ a i+1)
    {C : ℝ} (hc : 0 < C) (hl : ∀ᶠ i : ℕ in atTop, log i ≤ C * binaryGrid a i)
    (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k H : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ q : ℕ, 0 < q ∧ q ∣ 2^(n-m) ∧
        (∀ i, m ≤ i → i < n → q ∣ binaryGrid a i * 2^(n-1-i)) ∧
        (∀ i : Fin k, q ∣ binaryGrid a (n+i)) ∧ H ≤ q ∧
        log (n+(k:ℝ))+1 ≤ B * q := by
  let F := C*2^(a m+1)
  have hf : 0 < F := by unfold F; positivity
  refine ⟨3*F,by positivity,fun k H ↦ ?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl,ht.eventually_ge_atTop (F*H),ht.eventually_ge_atTop 1,
    eventually_ge_atTop m,eventually_ge_atTop k,eventually_gt_atTop 1]
    with n hn hH h₁ hm hk hp
  obtain ⟨q,hq,h₀,hp',hw,hu⟩ := common_divisor ha hd hm
  have he : log n ≤ F*q := by
    have h' : (binaryGrid a n:ℝ) ≤ 2^(a m+1)*(q:ℝ) := by exact_mod_cast hu
    exact hn.trans ((mul_le_mul_of_nonneg_left h' hc.le).trans_eq (mul_assoc ..).symm)
  refine ⟨q,hq,h₀,hp',fun i ↦ hw _ (Nat.le_add_right ..),
    Nat.cast_le.mp (le_of_mul_le_mul_left (le_trans hH he) hf),?_⟩
  have hs : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h₂ := log_le_log (by positivity : (0:ℝ) < n+(k:ℝ))
    (show (n:ℝ)+k ≤ 2*n by linarith)
  rw [log_mul (by norm_num) (by positivity)] at h₂
  change 1 ≤ log n at h₁
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end MovingMod

end RokickiConstant.GapModel
