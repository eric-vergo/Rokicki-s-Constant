/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModCompress

/-! # A moving modulus reduces the shell exponent by its logarithmic order -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

private theorem alphabet_cost {A δ e a : ℝ} (hp : 0 < a) (hu : a < 1) (ha : 0 < A) (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      (2*(⌈A*exp ((1-a)*log (log (2*n)))⌉₊:ℝ)+1)*exp (-((1-a+δ)*log (log n))) ≤ e := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp₁ := (tendsto_log_atTop.comp ht).const_mul_atTop hd
  have hv := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp₁)).const_mul (4*A+3)
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop 1,ht.eventually_ge_atTop 1,
    hv.eventually (gt_mem_nhds he)] with n hn hl h
  change 1 ≤ log n at hl
  change (4*A+3)*exp (-(δ*log (log n))) < e at h
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < log n := by linarith
  have hb : log (2*n) ≤ 2*log n := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num) hx]
  have hd' : 0 < 1-a := by linarith
  let E := exp ((1-a)*log (log n))
  have hE : 1 ≤ E := one_le_exp (mul_nonneg hd'.le (log_nonneg hl))
  have hf : exp ((1-a)*log (log (2*n))) ≤ 2*E := by
    have ht := log_le_log (log_pos (show (1:ℝ) < 2*n by linarith)) hb
    rw [log_mul (by norm_num) hs.ne'] at ht
    unfold E
    conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← exp_add,exp_le_exp]
    nlinarith [log_pos (by norm_num : (1:ℝ) < 2)]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ A*exp ((1-a)*log (log (2*n))) by positivity)
  calc
    _ ≤ ((4*A+3)*E)*exp (-((1-a+δ)*log (log n))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (4*A+3)*exp (-(δ*log (log n))) := by
      rw [mul_assoc]
      congr 1
      unfold E
      rw [← exp_add]; congr 1; ring
    _ ≤ e := h.le

def shellBound (Q : ℕ → ℕ) (A c b : ℝ) (n : ℕ) : Prop :=
  ∃ W : Finset (Fin n → ℕ), (W.card:ℝ) ≤ exp (b*n) ∧
    ∀ x, (∀ i ≥ n, near A x i ∧ x i ≡ primes i [MOD Q i]) → few c x n →
      (fun i : Fin n ↦ x (n+i)) ∈ W

theorem shell_words {A c b a : ℝ} {Q : ℕ → ℕ} (ha : 0 < A) (hc : 0 ≤ c)
    (hp : 0 < a) (hu : a < 1) (hb : c*(1-a) < b)
    (hg : ∀ᶠ i : ℕ in atTop, a*log (log i) ≤ log (Q i)) :
    ∀ᶠ n : ℕ in atTop, shellBound Q A c b n := by
  let δ := (b-c*(1-a))/(2*(c+1))
  have hd : 0 < δ := by unfold δ; have := sub_pos.mpr hb; positivity
  let d := c*(1-a+δ)
  have he : 0 < b-d := by
    have h : δ*(2*(c+1)) = b-c*(1-a) := div_mul_cancel₀ _ (by positivity)
    unfold d; nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [alphabet_cost hp hu ha hd he,eventually_gt_atTop 1,eventually_ge_atTop N,
    (tendsto_log_atTop.comp ht).eventually_gt_atTop 0] with n h hn hn' hl
  let R := (1-a+δ)*log (log n)
  let S := words n ⌈A*exp ((1-a)*log (log (2*n)))⌉₊ R d
  refine ⟨S.image fun w i ↦ decode Q (n+i.val) (w i),
    (Nat.cast_le.mpr card_image_le).trans ((word_bound n _ R d (b-d) h).trans_eq ?_),?_⟩
  · rw [add_sub_cancel]
  intro x hx hf
  refine mem_image.mpr ⟨fun i ↦ compress Q x (n+i),mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (compressed_letters hp hu ha hl hn (fun i hi ↦
      hN i (hn'.trans hi)) hx),?_⟩,funext fun i ↦ decode_eq (hx _ (Nat.le_add_right ..)).2⟩
  rw [weight_eq,exp_le_exp]
  have hh := few_compress Q hf (le_of_lt hl)
  unfold R d
  unfold few at hh
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-a+δ by linarith)]

end MovingMod

end RokickiConstant.GapModel
