/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridRational

/-! # All dyadic differences occur by one mismatch after a prescribed prefix -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

lemma prime_stride (i : ℕ) : 2*i ≤ primes i := by
  have ho (n : ℕ) (hn : 0 < n) : primes n % 2 = 1 := by
    have hp := primes_mono hn
    rw [show primes 0 = 2 from Nat.nth_prime_zero_eq_two] at hp
    exact Nat.odd_iff.mp ((Nat.prime_nth_prime n).odd_of_ne_two hp.ne')
  induction i with
  | zero => simp
  | succ n ih =>
    have hh : primes n < primes (n+1) := primes_mono (Nat.lt_succ_self n)
    have := ho (n+1) (by omega)
    by_cases h : n = 0
    · subst n
      exact (Nat.prime_nth_prime 1).two_le
    have := ho n (by omega)
    omega

/-- Both realizations use the same raised entries after j, until the
prime sequence overtakes the line. -/
noncomputable def patch (j D v i : ℕ) :=
  if i < j then primes i else if i = j then primes j+v else max (primes i) (primes j+D+i)

lemma patch_strict {j D v : ℕ} (hv : v ≤ D) : StrictMono (patch j D v) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hp : primes i < primes (i+1) := primes_mono (Nat.lt_succ_self i)
  by_cases h : i+1 = j
  · subst j
    simpa [patch] using hp.trans_le (Nat.le_add_right (primes (i+1)) v)
  by_cases hh : i = j
  · subst j
    unfold patch
    split_ifs <;> omega
  unfold patch
  split_ifs <;> omega

lemma patch_tail (j D v : ℕ) : ∀ᶠ i in atTop, patch j D v i = primes i := by
  filter_upwards [eventually_gt_atTop (primes j+D+j)] with i hi
  have := prime_stride i
  simp [patch,show ¬i < j by omega,show i ≠ j by omega,
    show primes j+D+i ≤ primes i by omega]

lemma patch_realizes (a : ℕ → ℕ) (j : ℕ) {D v : ℕ} (hv : v ≤ D) :
    ∃ u, realizes a (patch j D v) u := by
  have h : Summable (term (patch j D v)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (patch_tail j D v)
    apply (summable_nat_add_iff N).mp
    exact ((summable_nat_add_iff N).mpr (prime_realizes a).2.1.summable).congr fun i ↦ by
      rw [term,term,hN _ (by omega)]
  refine ⟨_,patch_strict hv,h.hasSum,?_,1,one_pos,?_⟩
  · filter_upwards [patch_tail j D v] with i hi
    rw [hi]
  filter_upwards [patch_tail j D v,eventually_ge_atTop 1] with i hi h₁
  simpa [hi] using log_nonneg (by exact_mod_cast h₁ : (1:ℝ) ≤ i)

lemma one_mismatch {x z : ℕ → ℕ} {u v : ℝ} {j : ℕ}
    (hx : HasSum (term x) u) (hz : HasSum (term z) v)
    (he : ∀ i, i ≠ j → x i = z i) :
    u-v = ((x j:ℝ)-z j)/2^(j+1) := by
  rw [← (hx.sub hz).tsum_eq,tsum_eq_single j]
  · rw [term,term,sub_div]
  intro i hi
  simp [term,he i hi]

theorem sharpGridLaw_proof : sharpGridLaw := by
  rintro a N d ⟨k,r,hr⟩
  let j := N+k+1
  have hj : N < j := by unfold j; omega
  let t := (2:ℤ)^(j+1-k)*r
  let D := t.toNat + (-t).toNat
  let x := patch j D t.toNat
  let z := patch j D (-t).toNat
  obtain ⟨u,hx⟩ := patch_realizes a j (Nat.le_add_right t.toNat (-t).toNat)
  obtain ⟨v,hz⟩ := patch_realizes a j (Nat.le_add_left (-t).toNat t.toNat)
  have he (i : ℕ) (hi : i ≠ j) : x i = z i := by simp [x,z,patch,hi]
  refine ⟨x,z,u,v,hx,hz,?_,?_,(patch_tail ..).and (patch_tail ..),j,he⟩
  · have ht : (x j:ℤ)-z j = t := by
      simp [x,z,patch]
    rw [one_mismatch hx.2.1 hz.2.1 he,show (x j:ℝ)-z j=t by exact_mod_cast ht,div_eq_iff
      (by positivity)]
    unfold t
    push_cast
    rw [← hr,← mul_assoc,← pow_add,Nat.sub_add_cancel (by unfold j; omega),mul_comm]
  intro i hi
  simp [x,z,patch,hi.trans_lt hj]

theorem rational_difference_iff (hg : fixedClusters) {a : ℕ → ℕ} (ha : aligned a) (r : ℚ) :
    (∃ x z u v, realizes a x u ∧ realizes a z v ∧ u-v = r) ↔ dyadic (r:ℝ) := by
  constructor
  · rintro ⟨x,z,u,v,hx,hz,hr⟩
    exact hr ▸ rationalGridLaw_proof hg a ha x z u v hx hz r hr
  intro hd
  obtain ⟨x,z,u,v,hx,hz,he,_⟩ := sharpGridLaw_proof a 0 r hd
  exact ⟨x,z,u,v,hx,hz,he⟩

end MovingMod

end RokickiConstant.GapModel
