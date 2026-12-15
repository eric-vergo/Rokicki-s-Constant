/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftAlphabet

/-! # A shell with edit rate c admits at most exp((c+o(1))n) distinct words -/

open Filter Finset Real Topology
namespace RokickiConstant.GapModel.LiftCount

def near (A : ℝ) (x : ℕ → ℕ) (i : ℕ) := |(x i:ℝ) - primes i| ≤ A*log i

def few (c : ℝ) (x : ℕ → ℕ) (n : ℕ) := edits x primes n * log (log n) ≤ c*n

private theorem in_letters {n : ℕ} {A : ℝ} {x : ℕ → ℕ} (hn : 1 < n) (ha : 0 < A)
    (hx : ∀ i ≥ n, near A x i) (i : Fin n) :
    x (n+i) ∈ letters (primes (n+i)) ⌈A*log (2*n)⌉₊ := by
  have hh := hx (n+i) (Nat.le_add_right ..)
  have hu := log_le_log (by positivity : 0 < ((n+i.val:ℕ):ℝ))
    (show ((n+i.val:ℕ):ℝ) ≤ 2*n by exact_mod_cast (show n+i.val ≤ 2*n by omega))
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hh.trans
    ((mul_le_mul_of_nonneg_left hu ha.le).trans (Nat.le_ceil _)))
  rw [neg_le_sub_iff_le_add] at h₁
  rw [sub_le_iff_le_add] at h₂
  have hl : primes (n+i) ≤ ⌈A*log (2*n)⌉₊ + x (n+i) := by
    conv_rhs => rw [add_comm]
    exact_mod_cast h₁
  have hr : x (n+i) ≤ ⌈A*log (2*n)⌉₊ + primes (n+i) := by exact_mod_cast h₂
  exact mem_Icc.mpr (by omega)

private theorem alphabet_cost {A δ e : ℝ} (ha : 0 < A) (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      (2*(⌈A*log (2*n)⌉₊:ℝ)+1)*exp (-((1+δ)*log (log n))) ≤ e := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_log_atTop.comp ht).const_mul_atTop hd
  have hv := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul (4*A+3)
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
  have hc := Nat.ceil_lt_add_one (show 0 ≤ A*log (2*n) from
    mul_nonneg ha.le (log_nonneg (by linarith)))
  calc
    _ ≤ ((4*A+3)*log n)*exp (-((1+δ)*log (log n))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (4*A+3)*exp (-(δ*log (log n))) := by
      rw [mul_assoc]
      congr 1
      conv_lhs => lhs; rw [← exp_log hs]
      rw [← exp_add]; congr 1; ring
    _ ≤ e := h.le

theorem shell_words {A c b : ℝ} (ha : 0 < A) (hc : 0 ≤ c) (hb : c < b) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Finset (Fin n → ℕ), (W.card:ℝ) ≤ exp (b*n) ∧
      ∀ x, (∀ i ≥ n, near A x i) → few c x n → (fun i : Fin n ↦ x (n+i)) ∈ W := by
  let δ := (b-c)/(2*(c+1))
  have hd : 0 < δ := by unfold δ; have := sub_pos.mpr hb; positivity
  let d := c*(1+δ)
  have he : 0 < b-d := by
    have h : δ*(2*(c+1)) = b-c := div_mul_cancel₀ _ (by positivity)
    unfold d; nlinarith
  filter_upwards [alphabet_cost ha hd he,eventually_gt_atTop 1] with n h hn
  let R := (1+δ)*log (log n)
  refine ⟨words n ⌈A*log (2*n)⌉₊ R d,(word_bound n _ R d (b-d) h).trans_eq ?_,?_⟩
  · rw [add_sub_cancel]
  intro x hx hf
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (in_letters hn ha hx),?_⟩
  rw [weight_eq,exp_le_exp]
  unfold R d
  unfold few at hf
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ 1+δ by positivity)]

end RokickiConstant.GapModel.LiftCount
