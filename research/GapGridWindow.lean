/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridQuietTargets

/-! # A lower bound for every positive rational tail after an unchanged run -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

lemma tail_pos {x : ℕ → ℕ} {u : ℝ} {n : ℕ} (hx : HasSum (term x) u)
    (he : ∀ i ≥ n, primes i ≤ x i) (hr : ∃ᶠ i in atTop, primes i < x i) :
    0 < u-primeSeries-partialRead x n := by
  have h : HasSum (delta x) (u-primeSeries) := hx.sub (prime_realizes (fun _ ↦ 0)).2.1
  obtain ⟨i,hi,hn⟩ := (hr.and_eventually (eventually_ge_atTop n)).exists
  unfold partialRead
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add n,add_sub_cancel_left]
  apply ((summable_nat_add_iff n).mpr h.summable).tsum_pos _ (i-n)
  · rw [Nat.sub_add_cancel hn,delta,term,term,← sub_div]
    exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (by positivity)
  intro j
  rw [delta,term,term,← sub_div]
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (he _ (by omega)))) (by positivity)

lemma prefix_value {n q : ℕ} {x : ℕ → ℕ} (hc : code n x ≡ code n primes [MOD q]) :
    ∃ z : ℤ, partialRead x n = q*(z:ℝ)/2^n := by
  obtain ⟨z,hz⟩ := hc.symm.dvd
  have he : (code n x:ℝ) - code n primes = q*(z:ℝ) := by exact_mod_cast hz
  have hs (w : ℕ → ℕ) : ∑ i ∈ range n, term w i = (code n w : ℝ) / 2^n :=
    by simpa using code_sum 0 n w
  exact ⟨z,by unfold partialRead delta; rw [sum_sub_distrib,hs,hs,← sub_div,he]⟩

theorem finiteQuietLaw_proof : finiteQuietLaw := by
  intro x u hx r hr A ha n L q hn hd hc hb he hw
  obtain ⟨z,hz⟩ := prefix_value hc
  obtain ⟨e,hlen,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hp := tail_pos hx (fun i hi ↦ (hb i hi).1) he
  have hv := local_tail ha.le (by omega : 1 ≤ n+L) (fun i hi ↦ (hb i (by omega)).2) hx
  have hsame : partialRead x (n+L) = partialRead x n := by
    have hh := constant_run (j := n) (L := L) (c := 0) (x := x)
      (fun i hi hu ↦ by rw [hw i hi hu,sub_self])
    simpa only [zero_div,sub_zero,sub_eq_zero] using hh
  rw [hsame,abs_of_pos hp] at hv
  have hs : (2:ℝ)^(n-e)*partialRead x n = z := by
    rw [hz,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel hlen]
    field_simp
  have hb' : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hbound : 1/(r.den:ℝ) ≤ (2:ℝ)^(n-e)*(u-primeSeries-partialRead x n) := by
    have hpos := mul_pos (by positivity : (0:ℝ) < 2^(n-e)) hp
    rw [mul_sub,hs] at hpos ⊢
    by_contra! ht
    have ht' := rational_step hr (z := z) (l := n-e) (by rwa [abs_of_pos hpos])
    linarith
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ hb' (by positivity),one_mul] at hh
  push_cast at hh ⊢
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(n-e))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hlen,← pow_add]
  exact hh.trans_eq (by ring)

end MovingMod

end RokickiConstant.GapModel
