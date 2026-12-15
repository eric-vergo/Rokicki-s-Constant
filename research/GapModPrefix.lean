/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModDyadicTargets
import research.GapCodeSum
import Mathlib.Algebra.BigOperators.ModEq

/-! # Matching earlier dyadic weights remove a full factor from the prefix count -/

open Finset Filter Real MeasureTheory
namespace RokickiConstant.GapModel
namespace MovingMod

theorem finiteRateLaw_proof : finiteRateLaw := by
  intro Q h r hr
  let a := log 2 / (2*(r+1))
  have hp : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  have he : a*(2*(r+1)) = log 2 := div_mul_cancel₀ _ (by positivity)
  have hl : log 2 ≤ 2 := log_le_self (by norm_num)
  have hh : 0 ≤ 1-a := by nlinarith
  have hu : 1-a < 1 := by linarith
  refine converseLaw_proof Q (1-a) hh hu (fun b hb ↦ h b (hb.trans hu)) r hr ?_
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

lemma prefix_congr {Q x : ℕ → ℕ} {m n q : ℕ} (h₀ : q ∣ 2^(n-m))
    (hp : ∀ i, m ≤ i → i < n → q ∣ Q i * 2^(n-1-i))
    (hx : ∀ i ≥ m, x i ≡ primes i [MOD Q i]) :
    code n x ≡ code n primes [MOD q] := by
  apply Nat.ModEq.sum
  intro i hi
  have hi' := mem_range.mp hi
  rcases lt_or_ge i m with h|h
  · have hd := h₀.trans (pow_dvd_pow (2:ℕ) (by omega : n-m ≤ n-1-i))
    exact (hd.mul_left (x i)).modEq_zero_nat.trans (hd.mul_left (primes i)).zero_modEq_nat
  exact ((hx i h).mul_right' _).of_dvd (hp i h hi')

noncomputable def numerators (n q D : ℕ) : Finset ℕ :=
  (range (D*2^n/q+1)).image fun d ↦ code n primes % q + q*d

lemma grid_prefix {Q x : ℕ → ℕ} {m n q D : ℕ} {y : ℝ} (h₀ : q ∣ 2^(n-m))
    (hp : ∀ i, m ≤ i → i < n → q ∣ Q i * 2^(n-1-i))
    (hx : ∀ i ≥ m, x i ≡ primes i [MOD Q i]) (ht : HasSum (term x) y)
    (hy : y ≤ D) : ∃ j ∈ numerators n q D, (∑ i ∈ range n, term x i) = (j:ℝ)/2^n := by
  have he : (∑ i ∈ range n, term x i) = (code n x:ℝ)/2^n := by simpa using code_sum 0 n x
  have hb : code n x ≤ D*2^n := by
    have hh := ht.summable.sum_le_tsum (range n) (fun i _ ↦ by unfold term; positivity)
    rw [ht.tsum_eq,he] at hh
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp (hh.trans hy)
  have hc : code n x % q = code n primes % q := prefix_congr h₀ hp hx
  exact ⟨_,mem_image.mpr ⟨code n x/q,mem_range.mpr
    (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hb)),by rw [← hc,Nat.mod_add_div]⟩,he⟩

lemma numerators_bound {m n q D : ℕ} (hq : 0 < q) (h₀ : q ∣ 2^(n-m)) :
    ((numerators n q D).card:ℝ) ≤ ((D:ℝ)+1)*2^n/q := by
  have hl : q ≤ 2^n := Nat.le_of_dvd (by positivity)
    (h₀.trans (pow_dvd_pow _ (Nat.sub_le n m)))
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_range,le_div_iff₀ (by positivity)]
  exact_mod_cast (show (D*2^n/q+1)*q ≤ (D+1)*2^n by
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hl)

end MovingMod

end RokickiConstant.GapModel
