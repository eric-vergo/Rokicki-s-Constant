/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleSharpTargets
import research.PrimeLagScale

/-! # Explicit consequences of the weighted estimate at two lags -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

private theorem double_opposite {d : ℕ} (hd : 0 < d) : opposite d (2*d) := by
  have hg : Nat.gcd d (2*d) = d := Nat.gcd_eq_left (by exact ⟨2,mul_comm _ _⟩)
  unfold opposite
  dsimp only
  rw [hg,Nat.div_self hd,Nat.mul_div_cancel _ hd]
  exact ⟨1,rfl⟩

theorem double_of_weighted {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ {η : ℝ}, 0 < η → weighted f (1/2-η)) : doubleLaw f := by
  intro η hη A hA
  filter_upwards [h hη (A+1) (by positivity),log_top.eventually_ge_atTop 2]
    with n hn hl d hd h₁
  have h₂ : ((2*d:ℕ):ℝ) ≤ (log n)^(A+1) := by
    rw [Real.rpow_add_one (by linarith : log n ≠ 0),Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul h₁ hl (by norm_num) ((Nat.cast_nonneg _).trans h₁)
  have hh := hn d (2*d) hd (by omega)
    ((Nat.cast_le.mpr (show d ≤ 2*d by omega)).trans h₂) h₂ (double_opposite hd)
  have hg : Nat.gcd d (2*d) = d := Nat.gcd_eq_left (by exact ⟨2,mul_comm _ _⟩)
  have h₃ (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
      (1/2-η)*n ≤ 2*(f n d a : ℝ)+f n (2*d) b := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
    have hu := hh a b ha hb
    rw [hg,weight,Nat.cast_mul,Nat.cast_ofNat] at hu
    linarith only [hu]
  constructor
  · by_cases ht : ∀ a : ℕ, a ≤ 1 → (1/6-η)*n ≤ (f n d a : ℝ)
    · exact ⟨d,by simp,ht⟩
    push Not at ht
    obtain ⟨a,ha,ha'⟩ := ht
    refine ⟨2*d,by simp,fun b hb ↦ ?_⟩
    linarith only [h₃ a b ha hb,ha',show 0 ≤ η*n by positivity]
  intro K _ hs b hb
  obtain ⟨a,ha,ha'⟩ := hs
  have hv : (f n d a : ℝ) ≤ K*n/d := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    (by rwa [mul_comm])
  rw [sub_mul,div_mul_eq_mul_div,mul_assoc (2:ℝ) K,mul_div_assoc]
  linarith only [h₃ a b ha hb,hv]

private theorem incompatible {c K g n d e x y : ℝ} (hc : 5*K < 2*c) (hK : 0 ≤ K)
    (hg : 1 ≤ g) (hn : 0 < n) (hd : 0 < d) (he : 0 < e)
    (hd' : d ≤ 2*e) (he' : e ≤ 2*d) (hx : d*x ≤ K*n) (hy : e*y ≤ K*n)
    (h : c*g*n ≤ e*x+d*y) : False := by
  have hs : 2*(e*e+d*d) ≤ 5*d*e := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr he')]
  have hc' : 5*K < 2*c*g :=
    hc.trans_le (le_mul_of_one_le_right (by linarith only [hc,hK]) hg)
  linarith only [mul_lt_mul_of_pos_right hc' (by positivity : 0 < d*e*n),
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d*e),
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ e*e),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ d*d),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ K*n)]

theorem fifth_of_weighted {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ {η : ℝ}, 0 < η → weighted f (1/2-η)) : fifthLaw f := by
  intro K hk hk' A ha
  have hη : 0 < (1-5*K)/4 := by linarith only [hk']
  filter_upwards [h hη A ha,eventually_gt_atTop 0]
    with n hn hn₀ d e hd he h₁ h₂ h₃ h₄ h₅ h₆ ho
  obtain ⟨a,ha,ha'⟩ := h₅
  obtain ⟨b,hb,hb'⟩ := h₆
  exact incompatible (by linarith only [hk']) hk (by exact_mod_cast Nat.gcd_pos_of_pos_left e hd)
    (by exact_mod_cast hn₀) (by exact_mod_cast hd) (by exact_mod_cast he)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) ha' hb' (hn d e hd he h₃ h₄ ho a b ha hb)

private theorem repeats (P : ℕ) (s : Finset ℕ) (d a k : ℕ) :
    ∑ i ∈ range (k*P), bitPair P s d a i = k * ∑ i ∈ range P, bitPair P s d a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp (i : ℕ) : bitPair P s d a (P+i) = bitPair P s d a i := by
      simp only [bitPair,digit,Nat.add_assoc,Nat.add_mod_left]
      split_ifs <;> rfl
    rw [Nat.succ_mul,add_comm (k*P),sum_range_add]
    simp_rw [hp]
    rw [ih,Nat.succ_mul,add_comm]

private theorem lower_upper (P : ℕ) (s : Finset ℕ) (z x y : ℕ)
    (h : ∀ a : ℕ, a ≤ 1 → ∀ d : ℕ, d ≤ 2 →
      ∑ i ∈ range P, bitPair P s d a i = if d = 0 then z else if d = 1 then x else y) :
    periodicBound P s z x y := by
  intro k a ha d hd
  dsimp only
  rw [← h a ha d hd,← repeats]
  have h₁ : k*P-d+(k*P-(k*P-d)) = k*P := by omega
  have h₂ := sum_range_add (bitPair P s d a) (k*P-d) (k*P-(k*P-d))
  rw [h₁] at h₂
  have h₃ : ∑ i ∈ range (k*P-(k*P-d)), bitPair P s d a (k*P-d+i) ≤ d := by
    refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro i _
      unfold bitPair
      split <;> decide
    rw [card_range,smul_eq_mul,mul_one]
    omega
  omega

/-- Balanced models 0011011001 and 001011, with endpoint losses at most the lag. -/
theorem controlsLaw_proof : controlsLaw := by
  constructor <;> apply lower_upper <;> intro a ha d hd <;>
    interval_cases a <;> interval_cases d <;> decide

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.double_of_weighted
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.fifth_of_weighted
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.controlsLaw_proof
