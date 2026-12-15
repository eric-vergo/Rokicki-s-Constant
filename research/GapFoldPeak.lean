/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapInnovationTargets

/-! # A uniform peak bound for the folded two-gap geometric distribution -/

open Finset
namespace RokickiConstant.GapCarry

private noncomputable def foldedTail (r a : ℝ) (b j : ℕ) :=
  (1-r)*r^b*(r^j/(1-a)-r^(2*j+1)/(1-a^2))

private theorem tail_nonneg {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (ha' : a < 1) (b j : ℕ) : 0 ≤ foldedTail r a b j := by
  have hp : a^2 ≤ a := by nlinarith
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') (by positivity)) (sub_nonneg.mpr
    (div_le_div₀ (pow_nonneg hr j) (pow_le_pow_of_le_one hr hr' (show j ≤ 2*j+1 by omega))
      (sub_pos.mpr ha') (by linarith)))

private theorem tail_peak {x r a : ℝ} (hx : 200 ≤ x) (hr : r = 1-2/x)
    (ha : 0 ≤ a) (ha' : a ≤ 1/16) (b j : ℕ) :
    foldedTail r a b j ≤ (29/50)/x := by
  have hx' : 0 < x := by linarith
  have hr' : 99/100 ≤ r := by
    have : 2/x ≤ 1/100 := (div_le_iff₀ hx').mpr (by linarith)
    linarith
  have hr₀ : 0 ≤ r := by linarith
  have hr₁ : r ≤ 1 := by linarith [show 0 < 2/x by positivity]
  have ht : 0 < 1-a^2 := by nlinarith
  have he : r^j/(1-a)-r^(2*j+1)/(1-a^2) =
      ((1+a)*r^j-r*(r^j)^2)/(1-a^2) := by
    rw [pow_succ,mul_comm 2 j,pow_mul]
    have : 0 < 1-a := by linarith
    field_simp
    ring
  have hu : ((1+a)*r^j-r*(r^j)^2)/(1-a^2) ≤ 29/100 := by
    apply (div_le_iff₀ ht).mpr
    nlinarith only [sq_nonneg (99/50*r^j-17/16),mul_le_mul_of_nonneg_right hr' (sq_nonneg (r^j)),
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ r^j by positivity),
      pow_le_pow_left₀ ha ha' 2]
  unfold foldedTail
  rw [he,show 1-r = 2/x by linarith]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/x*r^b)).trans ?_
  have := pow_le_one₀ hr₀ hr₁ (n := b)
  field_simp
  linarith

private theorem fold_step {r a : ℝ} (ha : a < 1) (ha' : 0 ≤ a) {u : ℕ}
    (hu : a = r^u) (b j : ℕ) :
    (1-r)*r^b*(r^j-r^(2*j+1)) = foldedTail r a b j - foldedTail r a b (j+u) := by
  have ht : 0 < 1-a^2 := by nlinarith
  have : 0 < 1-a := by linarith
  unfold foldedTail
  rw [show 2*(j+u)+1=2*j+1+u*2 by omega,pow_add r (2*j+1),pow_mul,pow_add r j,← hu]
  field_simp
  ring

theorem geometric_fold_range {x : ℝ} (hx : 200 ≤ x) (u : ℕ)
    (ha : (1-2/x)^u ≤ 1/16) {n : ℕ} (hn : 6 ≤ n) (he : Even n) (K : ℕ) :
    ∑ k ∈ range K, geometricPair x (n+4*u*k) ≤ (29/50)/x := by
  let r := 1-2/x
  let a := r^u
  let j := (n-6)/4
  let b := (n-6)/2%2
  have hx' : 0 < x := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hx').mpr (by linarith))
  have hr' : r ≤ 1 := sub_le_self _ (by positivity)
  have ha₀ : 0 ≤ a := pow_nonneg hr _
  change a ≤ 1/16 at ha
  have ha₁ : a < 1 := by linarith
  let f k := foldedTail r a b (j+u*k)
  have hm (k : ℕ) (_ : k ∈ range K) : geometricPair x (n+4*u*k) = f k - f (k+1) := by
    have hk : 4*u*k = 4*(u*k) := mul_assoc _ _ _
    obtain ⟨m,hm⟩ := he
    have he' : Even (n+4*u*k) := ⟨m+2*(u*k),by omega⟩
    unfold geometricPair f
    simp only [show 6 ≤ n+4*u*k ∧ Even (n+4*u*k) from ⟨by omega,he'⟩,
      show (n+4*u*k-6)/4=j+u*k by unfold j; omega,
      show (n+4*u*k-6)/2%2=b by unfold b; omega, mul_add u k 1, mul_one, ← add_assoc]
    exact fold_step ha₁ ha₀ (u := u) rfl b _
  rw [sum_congr rfl hm,sum_range_sub']
  refine (sub_le_self _ (tail_nonneg hr hr' ha₀ ha₁ _ _)).trans ?_
  simpa only [f,mul_zero,add_zero] using tail_peak hx (r := r) rfl ha₀ ha b j

end RokickiConstant.GapCarry
