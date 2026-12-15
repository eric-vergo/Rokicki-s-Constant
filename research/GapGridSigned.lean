/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridTargets

/-! # Prefix alignment and the signed error on a constant run -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

lemma shift_prefix {Q x : ℕ → ℕ} {m n k q j : ℕ} (hj : n ≤ j) (ht : j ≤ n+k)
    (h₀ : q ∣ 2^(n-m)) (hp : ∀ i, m ≤ i → i < n → q ∣ Q i * 2^(n-1-i))
    (hd : ∀ i : Fin k, q ∣ Q (n+i)) (hx : ∀ i ≥ m, x i ≡ primes i [MOD Q i]) :
    ∃ z : ℤ, partialRead x j = q*(z:ℝ)/2^j := by
  have hg : code j x ≡ code j primes [MOD q] := by
    refine prefix_congr (h₀.trans (pow_dvd_pow 2 (Nat.sub_le_sub_right hj m))) ?_ hx
    intro i hi hw
    rcases lt_or_ge i n with hu|hu
    · exact (hp i hi hu).trans (mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega)))
    have hh := hd ⟨i-n, by omega⟩
    simp only [Nat.add_sub_of_le hu] at hh
    exact dvd_mul_of_dvd_left hh _
  obtain ⟨z,hz⟩ := hg.symm.dvd
  have he : (code j x:ℝ) - code j primes = q*(z:ℝ) := by exact_mod_cast hz
  have hs (w : ℕ → ℕ) : ∑ i ∈ range j, term w i = (code j w : ℝ) / 2^j :=
    by simpa using code_sum 0 j w
  exact ⟨z,by unfold partialRead delta; rw [sum_sub_distrib,hs,hs,← sub_div,he]⟩

lemma constant_run {x : ℕ → ℕ} {j L : ℕ} {c : ℝ}
    (h : ∀ i, j ≤ i → i < j+L → (x i:ℝ)-primes i = c) :
    partialRead x (j+L) - partialRead x j = c/2^j - c/2^(j+L) := by
  let f (i : ℕ) := c/2^i
  have ht : ∑ i ∈ Ico j (j+L), delta x i = ∑ i ∈ Ico j (j+L), (f i - f (i+1)) := by
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    unfold f
    rw [delta,term,term,← sub_div,h i hl hu,pow_succ]
    field_simp
    ring
  unfold partialRead
  rw [← sum_Ico_eq_sub _ (by omega : j ≤ j+L),ht,
    sum_Ico_eq_sub _ (by omega : j ≤ j+L),sum_range_sub' f,sum_range_sub' f,
    sub_sub_sub_cancel_left]

lemma signed_bound {x : ℕ → ℕ} {u A B : ℝ} {j L l q : ℕ} (ha : 0 < A)
    (hj : 0 < j) (hq : 0 < q) (he : (2:ℝ)^j = 2^l*q)
    (hl : log ((j+L:ℕ):ℝ)+1 ≤ B*q)
    (hx : HasSum (term x) u) (hb : ∀ i ≥ j, near A x i)
    (hp : ∃ z : ℤ, partialRead x j = q*(z:ℝ)/2^j)
    {d : ℤ} (hr : ∀ i, j ≤ i → i ≤ j+L → (x i:ℝ)-primes i = q*(d:ℝ)) :
    ∃ w : ℤ, |2^l * (u-primeSeries)-w| ≤ 2*A*B/2^L := by
  obtain ⟨z,hz⟩ := hp
  have ht := constant_run (L := L) (fun i hi hu ↦ hr i hi hu.le)
  have hv := local_tail ha.le (by omega : 1 ≤ j+L) (fun i hi ↦ hb i (by omega)) hx
  have hd := hb (j+L) (by omega)
  unfold near at hd
  rw [hr _ (by omega) le_rfl] at hd
  have hu : |u-primeSeries-q*((z:ℝ)+d)/2^j| ≤ 2*A*B*q/2^(j+L) := by
    rw [show u-primeSeries-q*((z:ℝ)+d)/2^j =
      (u-primeSeries-partialRead x (j+L)) - q*(d:ℝ)/2^(j+L) by
        rw [hz] at ht
        rw [mul_add,add_div]
        linarith]
    refine (abs_sub ..).trans ?_
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(j+L))]
    refine (add_le_add hv (div_le_div_of_nonneg_right hd (by positivity))).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_left hl ha.le]) (by positivity)
  refine ⟨z+d,?_⟩
  have hh := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^l)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^l),← abs_mul,pow_add,he,
    abs_of_pos (by positivity : (0:ℝ) < 2^l)] at hh
  push_cast
  rw [show 2^l * (u-primeSeries) - ((z:ℝ)+d) =
      2^l * (u-primeSeries-q*((z:ℝ)+d)/(2^l*q)) by field_simp]
  exact hh.trans_eq (by field_simp)

end MovingMod

end RokickiConstant.GapModel
