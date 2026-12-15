/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModTargets
import research.GapLiftConverse

/-! # Compressing a congruent shell to a shorter edit alphabet -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod

noncomputable def compress (Q x : ℕ → ℕ) (i : ℕ) := x i / Q i + (primes i - primes i / Q i)

noncomputable def decode (Q : ℕ → ℕ) (i v : ℕ) :=
  primes i % Q i + Q i*(v - (primes i - primes i / Q i))

lemma decode_eq {Q x : ℕ → ℕ} {i : ℕ} (h : x i ≡ primes i [MOD Q i]) :
    decode Q i (compress Q x i) = x i := by
  rw [decode,compress,Nat.add_sub_cancel_right,← show x i % Q i = primes i % Q i from h,
    Nat.mod_add_div]

lemma few_compress (Q : ℕ → ℕ) {x : ℕ → ℕ} {c : ℝ} {n : ℕ} (h : LiftCount.few c x n)
    (hn : 0 ≤ log (log n)) : LiftCount.few c (compress Q x) n := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hn) h
  apply card_le_card
  intro i hi
  obtain ⟨hh,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hh,fun h ↦ he ?_⟩
  rw [compress,h,Nat.add_sub_of_le (Nat.div_le_self ..)]

lemma compressed_error {Q x : ℕ → ℕ} {i : ℕ} (h : x i ≡ primes i [MOD Q i]) :
    (Q i:ℝ)*|(compress Q x i:ℝ) - primes i| = |(x i:ℝ)-primes i| := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Q i))] -- the scalar
  rw [← abs_mul]
  apply congrArg abs
  have h₁ : (primes i % Q i:ℕ)+(Q i)*(x i / Q i) = x i := by
    rw [← show x i % Q i = primes i % Q i from h,Nat.mod_add_div]
  have h₂ := Nat.mod_add_div (primes i) (Q i)
  have hh := congrArg (Nat.cast : ℕ → ℝ) h₁
  have ht := congrArg (Nat.cast : ℕ → ℝ) h₂
  simp only [Nat.cast_add,Nat.cast_mul] at hh ht
  rw [compress,Nat.cast_add,Nat.cast_sub (Nat.div_le_self ..)]
  linear_combination hh - ht

open LiftCount

lemma compressed_letters {a A : ℝ} (ha : 0 < a) (hu : a < 1) (hA : 0 < A)
    {Q x : ℕ → ℕ} {n : ℕ} (hn : 0 < log (log n)) (hn' : 1 < n)
    (hg : ∀ i ≥ n, a*log (log i) ≤ log (Q i))
    (hx : ∀ i ≥ n, near A x i ∧ x i ≡ primes i [MOD Q i]) (i : Fin n) :
    compress Q x (n+i) ∈ letters (primes (n+i)) ⌈A*exp ((1-a)*log (log (2*n)))⌉₊ := by
  let j := n+i.val
  have hj : n ≤ j := Nat.le_add_right ..
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn')
  have hp := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hj)
  have hw : 0 < log j := hl.trans_le hp
  have hr : 0 < log (log j) := hn.trans_le (log_le_log hl hp)
  have hq : 0 < Q j := by
    have hh := (mul_pos ha hr).trans_le (hg j hj)
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hh
  have he : |(compress Q x j:ℝ)-primes j| ≤ A*exp ((1-a)*log (log j)) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq)
    rw [compressed_error (hx j hj).2]
    refine (hx j hj).1.trans ?_
    have ht := (le_log_iff_exp_le (Nat.cast_pos.mpr hq)).mp (hg j hj)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [mul_left_comm,← exp_add,show a*log (log j)+(1-a)*log (log j) = log (log j) by ring,
      exp_log hw]
  have h₂ : (j:ℝ) ≤ 2*n := by exact_mod_cast (by unfold j; omega : j ≤ 2*n)
  have hs := log_le_log hw (log_le_log (by positivity) h₂)
  have H := he.trans ((mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu.le))) hA.le).trans
    (Nat.le_ceil _))
  obtain ⟨h₁,h₃⟩ := abs_le.mp H
  rw [neg_le_sub_iff_le_add] at h₁
  rw [sub_le_iff_le_add] at h₃
  rw [add_comm] at h₁
  refine mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr ?_,?_⟩
  · conv_rhs => rw [Nat.add_comm]
    exact_mod_cast h₁
  · conv_rhs => rw [Nat.add_comm]
    exact_mod_cast h₃

end MovingMod

end RokickiConstant.GapModel
