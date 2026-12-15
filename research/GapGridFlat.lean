/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridTargets

/-! # A simultaneous plateau from bounded integer variation -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

lemma flat_pair {d f : ℕ → ℤ} {n k D L : ℕ}
    (hk : (4*D+1)*L < k)
    (hd : ∀ i j, n ≤ i → i ≤ j → j < n+k → d i ≤ d j)
    (hf : ∀ i j, n ≤ i → i ≤ j → j < n+k → f i ≤ f j)
    (hb : ∀ i, n ≤ i → i < n+k → |d i| ≤ D ∧ |f i| ≤ D) :
    ∃ j ≥ n, j+L < n+k ∧
      ∀ i, j ≤ i → i ≤ j+L → d i = d j ∧ f i = f j := by
  by_contra! h
  have hstep (j : ℕ) (hn : n ≤ j) (he : j+L < n+k) :
      d j+f j < d (j+L)+f (j+L) := by
    obtain ⟨i,hi,hi',hu⟩ := h j hn he
    have := hd j i hn hi (by omega)
    have := hf j i hn hi (by omega)
    have := hd i (j+L) (by omega) hi' he
    have := hf i (j+L) (by omega) hi' he
    omega
  have hg (r : ℕ) (hr : r ≤ 4*D+1) :
      d n+f n+r ≤ d (n+r*L)+f (n+r*L) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hh := Nat.mul_le_mul_right L hr
      rw [Nat.succ_mul] at hh ⊢
      have := hstep (n+r*L) (by omega) (by omega)
      specialize ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have := hg (4*D+1) le_rfl
  obtain ⟨hl,hr⟩ := hb n le_rfl (by omega)
  obtain ⟨hl',hr'⟩ := hb (n+(4*D+1)*L) (by omega) (by omega)
  simp only [abs_le] at hl hr hl' hr'
  omega

lemma displacement {n k q : ℕ} {x : ℕ → ℕ} {A B : ℝ} (ha : 0 < A)
    (hn : 0 < n) (hq : 0 < q) (hs : primes (n+k)-primes n ≤ q)
    (hu : log (n+(k:ℝ))+1 ≤ B*q)
    (hx : StrictMono x) (hb : ∀ i ≥ n, near A x i)
    (hc : ∀ i : Fin k, x (n+i) ≡ primes (n+i) [MOD q]) :
    ∃ d : ℕ → ℤ, (∀ i, n ≤ i → i < n+k →
      (x i:ℝ)-primes i = q*(d i:ℝ) ∧ |d i| ≤ ⌈A*B⌉₊) ∧
      ∀ i j, n ≤ i → i ≤ j → j < n+k → d i ≤ d j := by
  have hw (i : ℕ) : ∃ z : ℤ, n ≤ i → i < n+k →
      (x i:ℤ)-primes i = q*z := by
    by_cases h : n ≤ i ∧ i < n+k
    · have hg := hc ⟨i-n,by omega⟩
      simp only [Nat.add_sub_of_le h.1] at hg
      obtain ⟨z,hz⟩ := hg.symm.dvd
      exact ⟨z,fun _ _ ↦ hz⟩
    exact ⟨0,by omega⟩
  choose d hd using hw
  refine ⟨d,?_,?_⟩
  · intro i hi h
    have hh : (x i:ℝ)-primes i = q*(d i:ℝ) := by exact_mod_cast hd i hi h
    refine ⟨hh,?_⟩
    have ht := log_le_log (by exact_mod_cast (hn.trans_le hi) : (0:ℝ) < i)
      (show (i:ℝ) ≤ n+(k:ℝ) by exact_mod_cast h.le)
    have hv := (hb i hi).trans (mul_le_mul_of_nonneg_left
      (show log i ≤ B*q by linarith) ha.le)
    rw [hh,abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)] at hv
    have : |(d i:ℝ)| ≤ A*B := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q)
      exact hv.trans_eq (by ring)
    exact_mod_cast this.trans (Nat.le_ceil _)
  intro i j hi hij hj
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  by_contra! h
  have hh := Int.mul_le_mul_of_nonneg_left (show d j+1 ≤ d i by omega)
    (Int.natCast_nonneg q)
  rw [mul_add,mul_one] at hh
  have := hd i hi (by omega)
  have := hd j (by omega) hj
  have := hx hlt
  have := primes_mono.monotone hi
  have := primes_mono.monotone hj.le
  omega

end MovingMod

end RokickiConstant.GapModel
