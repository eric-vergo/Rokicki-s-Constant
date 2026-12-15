/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModWidth

/-! # Variable-modulus baseline without fixed-modulus seams -/

open Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod

/-- Sufficient room for a singleton carrying up to two units. -/
noncomputable def base (Q : ℕ → ℕ) (A : ℕ) : ℕ → ℕ
  | 0 => primes 0
  | i+1 =>
    if i < A ∨ base Q A i + 3*Q i ≤ primes (i+1) then primes (i+1)
    else primes (i+1) + Q (i+1)*((base Q A i + 3*Q i - primes (i+1))/Q (i+1)+1)

variable {Q : ℕ → ℕ} {A : ℕ}

lemma defect (hm : Monotone Q) (i : ℕ) :
    ∃ j ≤ i, base Q A i ≤ primes j + 4*Q i*(i-j) := by
  induction i with
  | zero => exact ⟨0,le_rfl,by simp [base]⟩
  | succ i ih =>
    rw [base]
    split
    · exact ⟨_,le_rfl,by simp⟩
    obtain ⟨j,hj,hb⟩ := ih
    refine ⟨j,by omega,?_⟩
    rw [show i+1-j = i-j+1 by omega,Nat.mul_succ,Nat.mul_succ]
    have := Nat.mul_div_le (base Q A i + 3*Q i - primes (i+1)) (Q (i+1))
    have hq : Q i ≤ Q (i+1) := hm (Nat.le_succ i)
    have hd := Nat.mul_le_mul_right (i-j) (Nat.mul_le_mul_left 4 hq)
    omega

lemma fixed (Q : ℕ → ℕ) {i : ℕ} (hi : i ≤ A) : base Q A i = primes i := by
  cases i with
  | zero => rfl
  | succ i => rw [base,ite_eq_left (Or.inl (by omega))]

lemma baseline (Q : ℕ → ℕ) (A i : ℕ) :
    primes i ≤ base Q A i ∧ base Q A i ≡ primes i [MOD Q i] := by
  cases i with
  | zero => exact ⟨le_rfl,Nat.ModEq.refl _⟩
  | succ i => rw [base]; split <;> simp [Nat.ModEq,Nat.add_mod]

lemma apart (hp : ∀ i, 0 < Q i) {i : ℕ} (hi : A ≤ i) :
    base Q A i + 3*Q i ≤ base Q A (i+1) := by
  conv_rhs => rw [base]
  split
  · omega
  have := Nat.lt_mul_div_succ (base Q A i + 3*Q i - primes (i+1)) (hp (i+1))
  omega

lemma tiny_add {H K : ℕ → ℕ} (hh : tinyCap H) (hk : tinyCap K) :
    tinyCap (fun i ↦ H i + K i) := by
  intro ε he
  filter_upwards [hh (ε/2) (by positivity),hk (ε/2) (by positivity)] with i hi hj
  push_cast
  linarith

lemma tiny_le {H : ℕ → ℕ} (hh : tinyCap H) :
    ∀ᶠ i : ℕ in atTop, H i ≤ primes i := by
  filter_upwards [hh 1 one_pos,loglog_grows.eventually_ge_atTop 1] with i hi hl
  have h := (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans hi
  rw [one_mul] at h
  exact (Nat.cast_le.mp (h.trans (log_le_self (Nat.cast_nonneg _)))).trans
    (primes_mono.id_le _)

/-- H bounds the baseline and one block of digit edits combined. -/
structure Plan (Q : ℕ → ℕ) (θ : ℝ) (N : ℕ) where
  hm : Monotone Q
  hp : ∀ i, 0 < Q i
  nonneg : 0 ≤ θ
  lt : θ < 1
  A : ℕ
  start : N ≤ A
  H : ℕ → ℕ
  tiny : tinyCap H
  cap : ∀ i ≥ A, H i ≤ primes i
  reserve : ∀ i ≥ A, base Q A i + Q i*2^width θ i ≤ primes i + H i

lemma exists_plan (hm : Monotone Q) (hp : ∀ i, 0 < Q i) (hr : room Q)
    {θ : ℝ} (ht : 0 ≤ θ) (hu : θ < 1) (hw : tinyCap (fun i ↦ Q i*2^width θ i))
    (N : ℕ) : Nonempty (Plan Q θ N) := by
  obtain ⟨B,hb,hd⟩ := hr
  have hh := tiny_add hb hw
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((tiny_le hh).and hd)
  refine ⟨⟨hm,hp,ht,hu,a+N,by omega,_,hh,fun i hi ↦ (ha i (by omega)).1,?_⟩⟩
  intro i hi
  obtain ⟨j,hj,hz⟩ := defect (A := a+N) hm i
  have h := hz.trans ((ha i (by omega)).2 j hj)
  omega

end MovingMod

end RokickiConstant.GapModel
