/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxRectangle
import research.GapBoxReading
import research.GapBoxFraction

/-! # Simultaneous rational totals above the two prime sums -/

open Filter Finset Real
namespace RokickiConstant.GapModel
namespace Box

lemma composite {B M N : ℕ} {x : ℕ → ℕ} (hx : output B M N x)
    (hf : ∃ᶠ i in atTop, x i ≠ primes i) :
    ∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime := by
  obtain ⟨hs,_,hl,_,_,_,_,_,_,hr⟩ := hx
  apply frequently_atTop.mpr
  intro L
  obtain ⟨i,hi,hne⟩ := frequently_atTop.mp hf L
  have he : ∃ j, i ≤ j ∧ x j = primes j := by
    by_contra! h
    let t := log B + 1
    obtain ⟨n,hn,hg,hc,hp⟩ := ((hr t (by unfold t; linarith)).and
      ((loglog_grows.eventually_gt_atTop t).and
        ((eventually_ge_atTop i).and (eventually_gt_atTop 0)))).exists
    have hu : edits x primes n = n := by
      unfold edits
      rw [filter_eq_self.mpr (fun k hk ↦ h k (hc.trans (mem_Ico.mp hk).1)),Nat.card_Ico]
      omega
    rw [hu,mul_comm] at hn
    exact (mul_lt_mul_of_pos_right hg (show 0 < (n:ℝ) by positivity)).not_ge hn
  obtain ⟨hj,heq⟩ := Nat.find_spec he
  have hij : i < Nat.find he := lt_of_le_of_ne hj (by rintro he'; exact hne (he' ▸ heq))
  let k := Nat.find he - 1
  have hk : i ≤ k := by unfold k; omega
  have hg : primes k < x k := lt_of_le_of_ne (hl k) fun h ↦
    Nat.find_min he (show k < Nat.find he by unfold k; omega) ⟨hk,h.symm⟩
  have hu : x k < primes (k+1) := by
    rw [show k+1 = Nat.find he by unfold k; omega,← heq]
    exact hs (by unfold k; omega)
  exact ⟨k,hi.trans hk,hg,hu,fun hp ↦ hu.not_ge (next_prime_le hg hp)⟩

lemma prime_sum {b : ℕ} (hb : 2 ≤ b) : Summable (entry b primes) :=
  Switch.base_summable (z := primes) ErdosPrimeSeries.summable_primeSeries
    (by exact_mod_cast hb : 2 ≤ (b:ℝ))

lemma lower {x : ℕ → ℕ} {b : ℕ} {y : ℝ} (hb : 2 ≤ b) (hx : ∀ i, primes i ≤ x i)
    (hy : HasSum (entry b x) y) : (∑' i, entry b primes i) ≤ y :=
  ((prime_sum hb).tsum_le_tsum (fun i ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hx i)) (by positivity))
    hy.summable).trans_eq hy.tsum_eq

theorem rationalLaw_proof : rationalLaw := by
  intro b c M N hb hc h hm
  obtain ⟨l,u,s,t,hl,hs,hf⟩ := rectangleLaw_proof b c M N hb hc h hm
  obtain ⟨_,h₀,h₁,h₂⟩ := hf l ⟨le_rfl,hl.le⟩ s ⟨le_rfl,hs.le⟩
  obtain ⟨q,hq,hq'⟩ := rat_choice hb hl
  obtain ⟨r,hr,hr'⟩ := rat_choice hc hs
  obtain ⟨x,hx,hy,hz⟩ := hf q ⟨hq.1.le,hq.2.le⟩ r ⟨hr.1.le,hr.2.le⟩
  exact ⟨q,r,x,hx,hy,hz,(lower hb h₀.2.2.1 h₁).trans_lt hq.1,
    (lower hc h₀.2.2.1 h₂).trans_lt hr.1,hq',hr',
    composite hx (changes hb hy (prime_sum hb) hq'),
    contains_of_stable hx.2.2.2.2.2.2.1 ∅⟩

/-- In particular the mod-four reading can be preserved while
the unbounded entries give rational totals at bases two and three. -/
theorem two_three (M N : ℕ) (hm : 0 < M) :
    ∃ (q r : ℚ) (x : ℕ → ℕ), output 6 M N x ∧
      HasSum (term x) q ∧ HasSum (entry 3 x) r ∧
      ErdosPrimeSeries.primeSeries < q ∧ ¬dyadic (q-ErdosPrimeSeries.primeSeries) ∧
      offGrid 3 r ∧ (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) ∧
      containsReadings (sourceField ∅) x := by
  obtain ⟨q,r,x,hx,h₁,h₂,hq,_,hq',hr',hc,ha⟩ :=
    rationalLaw_proof 2 3 M N (by decide) (by decide) (by decide) hm
  have he : entry 2 = term := by funext z i; simp [entry,term]
  rw [he] at h₁ hq
  unfold offGrid at hq'
  rw [he] at hq'
  exact ⟨q,r,x,hx,h₁,h₂,hq,by simp only [Nat.cast_ofNat] at hq'; exact hq',hr',hc,ha⟩

end Box

end RokickiConstant.GapModel
