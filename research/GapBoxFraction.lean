/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxReadingTargets

/-! # Avoiding finite prefix corrections at any integer base -/

open Filter Finset
namespace RokickiConstant.GapModel
namespace Box

private lemma avoids {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hbp : b < p)
    {x y : ℝ} (hy : y-x = 1/(p:ℝ)) {j k : ℕ} {u v : ℤ}
    (hx : (b:ℝ)^j*x = u) (hv : (b:ℝ)^k*y = v) : False := by
  have he : (b:ℝ)^(j+k)*(1/(p:ℝ)) = ((b:ℤ)^j*v - (b:ℤ)^k*u : ℤ) := by
    rw [← hy,pow_add]
    push_cast
    rw [← hx,← hv]
    ring
  have hp0 := hp.pos
  rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity)] at he
  have hd : (p:ℤ) ∣ (b:ℤ)^(j+k) := by
    refine ⟨(b:ℤ)^j*v - (b:ℤ)^k*u,?_⟩
    rw [mul_comm]
    exact_mod_cast he
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have h : p ∣ b := by exact_mod_cast hp'.dvd_of_dvd_pow hd
  exact hbp.not_ge (Nat.le_of_dvd (by omega) h)

lemma rat_choice {b : ℕ} (hb : 2 ≤ b) {l r : ℝ} (h : l < r) :
    ∃ q : ℚ, (q:ℝ) ∈ Set.Ioo l r ∧ offGrid b q := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  by_cases ho : offGrid b q
  · exact ⟨q,⟨hq,hq'⟩,ho⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(r-q))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (b+1) n)
  have hbp : b < p := by omega
  have hp0 := hprime.pos
  have ht : (1:ℝ)/p < r-q := by
    have hh := hn.trans_le (Nat.cast_le.mpr (show n ≤ p by omega))
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hh
    linarith
  refine ⟨q+1/p,?_,?_⟩
  · push_cast
    exact ⟨lt_add_of_lt_of_nonneg hq (by positivity),by linarith⟩
  obtain ⟨j,u,hu⟩ := not_not.mp ho
  rintro ⟨k,v,hv⟩
  refine avoids hb hprime hbp ?_ hu hv
  push_cast; ring

lemma changes {b : ℕ} (hb : 2 ≤ b) {q : ℚ} {x : ℕ → ℕ} (hs : HasSum (entry b x) q)
    (hp : Summable (entry b primes)) (ho : offGrid b q) : ∃ᶠ i in atTop, x i ≠ primes i := by
  by_contra h
  simp only [not_frequently,not_not] at h
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have ht : (∑' n, entry b x (n+k)) = ∑' n, entry b primes (n+k) :=
    tsum_congr fun n ↦ by rw [entry, entry, hk _ (by omega)]
  apply ho
  refine ⟨k,∑ i ∈ range k, ((x i:ℤ)-primes i)*(b:ℤ)^(k-(i+1)),?_⟩
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add k,
    ← hp.sum_add_tsum_nat_add k,ht,add_sub_add_right_eq_sub,← sum_sub_distrib,mul_sum]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  have hh := Nat.sub_add_cancel (show i+1 ≤ k from mem_range.mp hi)
  rw [entry,entry,← sub_div,← mul_div_assoc,div_eq_iff (by positivity)]
  conv_lhs => lhs; rw [← hh,pow_add]
  ring

end Box

end RokickiConstant.GapModel
