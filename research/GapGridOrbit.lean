/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridFlat
import research.GapGridSigned

/-! # Joint returns to the integer grid for two aligned realizations -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount
open ErdosPrimeSeries

lemma pair_cutoff {a x z : ℕ → ℕ} {u v : ℝ} (hx : realizes a x u) (hz : realizes a z v)
    (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ m ≥ M, 0 < m ∧ ∀ i ≥ m,
      (near A x i ∧ x i ≡ primes i [MOD binaryGrid a i]) ∧
      (near A z i ∧ z i ≡ primes i [MOD binaryGrid a i]) := by
  obtain ⟨_,_,hg,A,hA,h⟩ := hx
  obtain ⟨_,_,hg',B,hB,h'⟩ := hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.and hg).and (h'.and hg'))
  refine ⟨A+B,by positivity,N+M+1,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨⟨hx,hc⟩,⟨hz,hd⟩⟩ := hN i (by omega)
  have hl := log_nonneg (by exact_mod_cast (by omega : 1 ≤ i) : (1:ℝ) ≤ i)
  exact ⟨⟨hx.trans (mul_le_mul_of_nonneg_right (by linarith) hl),hc⟩,
    ⟨hz.trans (mul_le_mul_of_nonneg_right (by linarith) hl),hd⟩⟩

lemma orbit_window {a x z : ℕ → ℕ} {u v : ℝ} {A B : ℝ} {m n k q L : ℕ}
    (ha : 0 < A) (hm : 0 < m) (hn : m ≤ n)
    (hx : StrictMono x) (hz : StrictMono z) (hu : HasSum (term x) u) (hv : HasSum (term z) v)
    (h : ∀ i ≥ m, (near A x i ∧ x i ≡ primes i [MOD binaryGrid a i]) ∧
      (near A z i ∧ z i ≡ primes i [MOD binaryGrid a i]))
    (hk : (4*⌈A*B⌉₊+1)*L < k) (hq : 0 < q)
    (h₀ : q ∣ 2^(n-m)) (hp : ∀ i, m ≤ i → i < n → q ∣ binaryGrid a i * 2^(n-1-i))
    (hd : ∀ i : Fin k, q ∣ binaryGrid a (n+i))
    (hs : primes (n+k)-primes n ≤ q) (hl : log (n+(k:ℝ))+1 ≤ B*q) :
    ∃ l ≥ m, ∃ i j : ℤ, |2^l*(u-primeSeries)-i| ≤ 2*A*B/2^L ∧
      |2^l*(v-primeSeries)-j| ≤ 2*A*B/2^L := by
  obtain ⟨d,hdx,hdd⟩ := displacement ha (hm.trans_le hn) hq hs hl hx
    (fun i hi ↦ (h i (hn.trans hi)).1.1)
    (fun i ↦ (h _ (hn.trans (Nat.le_add_right ..))).1.2.of_dvd (hd i))
  obtain ⟨f,hfz,hff⟩ := displacement ha (hm.trans_le hn) hq hs hl hz
    (fun i hi ↦ (h i (hn.trans hi)).2.1)
    (fun i ↦ (h _ (hn.trans (Nat.le_add_right ..))).2.2.of_dvd (hd i))
  obtain ⟨j,hj,hj',hr⟩ := flat_pair hk hdd hff
    (fun i hi ht ↦ ⟨(hdx i hi ht).2,(hfz i hi ht).2⟩)
  obtain ⟨e,he,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₀
  have he' : (2:ℝ)^j = 2^(j-e)*q := by
    rw [heq,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel (by omega)]
  have hl' : log ((j+L:ℕ):ℝ)+1 ≤ B*q := by
    refine le_trans (add_le_add_left ?_ _) hl
    exact log_le_log (by exact_mod_cast (by omega : 0 < j+L))
      (by exact_mod_cast hj'.le)
  have hi : 0 < j := by omega
  obtain ⟨r,hr'⟩ := signed_bound ha hi hq he' hl' hu (fun i ht ↦ (h i (by omega)).1.1)
    (shift_prefix hj (by omega : j ≤ n+k) h₀ hp hd (fun i ht ↦ (h i ht).1.2))
    (d := d j) fun i ht he ↦ by
      rw [← (hr i ht he).1]
      exact (hdx i (by omega) (by omega)).1
  obtain ⟨s,hs'⟩ := signed_bound ha hi hq he' hl' hv (fun i ht ↦ (h i (by omega)).2.1)
    (shift_prefix hj (by omega : j ≤ n+k) h₀ hp hd (fun i ht ↦ (h i ht).2.2))
    (d := f j) fun i ht he ↦ by
      rw [← (hr i ht he).2]
      exact (hfz i (by omega) (by omega)).1
  exact ⟨j-e,by omega,r,s,hr',hs'⟩

theorem gridOrbitLaw_proof : gridOrbitLaw := by
  rintro hg a ⟨ham,had,C,hc,hl⟩ x z u v hx hz ε hε M
  obtain ⟨A,ha,m,hm,hm',h⟩ := pair_cutoff hx hz M
  obtain ⟨B,hB,hgrid⟩ := late_grid ham had hc hl m
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < ε/(2*A*B)) (by norm_num : (1/2:ℝ) < 1)
  rw [div_pow,one_pow,lt_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul] at hL
  let k := (4*⌈A*B⌉₊+1)*L+1
  obtain ⟨H,hH⟩ := hg k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hgrid k H)
  obtain ⟨n,hn,hs⟩ := hH (N+m)
  obtain ⟨q,hq,h₀,hp,hd,hu,ht⟩ := hN n (by omega)
  obtain ⟨l,hl',i,j,h₁,h₂⟩ := orbit_window ha hm' (by omega : m ≤ n)
    hx.1 hz.1 hx.2.1 hz.2.1 h (Nat.lt_succ_self _) hq h₀ hp hd (hs.trans hu) ht
  exact ⟨l,hm.trans hl',i,j,h₁.trans_lt hL,h₂.trans_lt hL⟩

end MovingMod

end RokickiConstant.GapModel
