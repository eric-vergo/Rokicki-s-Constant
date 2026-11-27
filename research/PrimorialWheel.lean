/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimorialWheelTargets
import research.GapWheelIdentity
import research.GapTailWitness

/-! # The first composite contributing to the primorial wheel surplus -/

open Real Filter Topology
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

private theorem prime_of_coprime_below_square {p x : ℕ} (hp : p.Prime) (hx : p ≤ x)
    (hs : x < p ^ 2) (hc : x.Coprime (primorial (p - 1))) : x.Prime := by
  by_contra h
  have hmin := Nat.minFac_sq_le_self (hp.pos.trans_le hx) h
  have hpm := Nat.minFac_prime (n := x) (by have := hp.two_le; omega)
  have hlt : x.minFac < p := by nlinarith
  exact Nat.not_coprime_of_dvd_of_dvd hpm.one_lt (Nat.minFac_dvd _)
    (hpm.dvd_primorial_iff.mpr (by omega)) hc

/-- The primorial shared-prefix inequalities hold even at the initial prime two. -/
theorem primorialBounds_proof : primorialBounds := by
  intro n
  let p := Nat.nth Nat.Prime n
  let W := primorial (p - 1)
  let k := Nat.count Nat.Prime (p ^ 2)
  let L := sharedGaps n
  have hp : p.Prime := Nat.prime_nth_prime n
  have hW : 0 < W := primorial_pos _
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnk : n < k := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    (show p < p ^ 2 by have := hp.two_le; nlinarith)
  have hidx : n + L + 1 = k := by change n + (k - n - 1) + 1 = k; omega
  have hb : beyondFactors W n := fun q hq hqd ↦ by
    have := hq.dvd_primorial_iff.mp hqd
    change q < p
    have := hp.two_le
    omega
  have hcop (i : ℕ) (hi : n ≤ i) : (Nat.nth Nat.Prime i).Coprime W :=
    (Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr fun hd ↦
      (hmono.monotone hi).not_gt (hb _ (Nat.prime_nth_prime i) hd)
  have hagree (j : ℕ) (hj : j < L) :
      coprimeSuccessor W (Nat.nth Nat.Prime (n + j)) 0 = Nat.nth Nat.Prime (n + j + 1) := by
    let a := Nat.nth Nat.Prime (n + j)
    let b := Nat.nth Nat.Prime (n + j + 1)
    have hab : a < b := hmono (by omega)
    have hbs : b < p ^ 2 := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 (by omega : n + j + 1 < k)
    have hinf : (Set.ofPred fun x : ℕ ↦ a < x ∧ x.Coprime W).Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro m
      refine ⟨1 + (a + m + 1) * W, ⟨?_, by simp [Nat.coprime_add_mul_right_left]⟩, ?_⟩ <;>
        nlinarith [Nat.le_mul_of_pos_right (a + m + 1) hW]
    have hleast := Nat.isLeast_nth_of_infinite hinf 0
    let s := coprimeSuccessor W a 0
    have hs : a < s ∧ s.Coprime W := Nat.nth_mem_of_infinite hinf 0
    have hsb : s ≤ b := hleast.2 ⟨⟨hab, hcop _ (by omega)⟩, by simp⟩
    have hps := prime_of_coprime_below_square hp ((hmono.monotone (Nat.le_add_right n j)).trans hs.1.le)
      (hsb.trans_lt hbs) hs.2
    exact hsb.antisymm ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hps).2 hs.1)
  have hupper := (surplus_bounds_of_agree hW hb hagree).2
  refine ⟨?_, hupper⟩
  have hsq : (p ^ 2).Coprime W := (hcop n le_rfl).pow_left 2
  have hmem : p ^ 2 ∈ Finset.Ioo (Nat.nth Nat.Prime (n + L)) (Nat.nth Nat.Prime (n + L + 1)) := by
    rw [hidx]
    refine Finset.mem_Ioo.mpr ⟨(Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1
      (by omega : n + L < k), lt_of_le_of_ne (Nat.le_nth_count Nat.infinite_setOfPred_prime _) ?_⟩
    intro he
    exact Nat.Prime.not_prime_pow (x := p) (n := 2) (by decide) (he ▸ Nat.prime_nth_prime k)
  have hw : 1 ≤ skippedWeight W (n + L) := by
    apply (one_le_wheelValue hW hsq).trans
    apply Finset.single_le_sum (f := wheelValue W)
    · exact fun y hy ↦ (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le
    · exact Finset.mem_filter.mpr ⟨hmem, hsq⟩
  have hs := skippedCompositeIdentity_proof W n hW hb
  refine (div_le_div_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 2 ^ (L + 1))).trans ?_
  change _ ≤ gapTail n - wheelValue W p
  rw [← hs.tsum_eq]
  apply hs.summable.le_tsum L
  intro i _
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun y hy ↦ (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le

/-- Explicit logarithmic precision of the primorial wheel, for every starting prime. -/
theorem primorial_log_bounds (n : ℕ) :
    let p : ℝ := Nat.nth Nat.Prime n
    let L : ℝ := sharedGaps n
    L - (7 + 4 * log p / log 2) ≤ -log (primorialSurplus n) / log 2 ∧
      -log (primorialSurplus n) / log 2 ≤ L + 1 := by
  let p : ℝ := Nat.nth Nat.Prime n
  let L := sharedGaps n
  have hp : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hp0 : 0 < p := by linarith
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hnk : n < Nat.count Nat.Prime (Nat.nth Nat.Prime n ^ 2) :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 (by have := (Nat.prime_nth_prime n).two_le; nlinarith)
  have hidx : ((n + L : ℕ) : ℝ) ≤ p ^ 2 := by
    dsimp only [p]
    exact_mod_cast (show n + L ≤ Nat.nth Nat.Prime n ^ 2 by
      have hc := Nat.count_le (p := Nat.Prime) (n := Nat.nth Nat.Prime n ^ 2)
      dsimp [L, sharedGaps]; omega)
  have htail : gapTail (n + L) ≤ 128 * p ^ 4 := by
    rw [gapTail_eq]
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    apply (GapTailWitness.primeTail_le _).trans
    calc
      _ ≤ 16 * ((p ^ 2 + 4) ^ 2 + 2 * (p ^ 2 + 4) + 3) := by gcongr
      _ ≤ 128 * p ^ 4 := by nlinarith only [mul_nonneg (show 0 ≤ p ^ 2 - 4 by nlinarith) (show 0 ≤ p ^ 2 + 4 by positivity)]
  obtain ⟨hlo, hhi⟩ := primorialBounds_proof n
  have hs : 0 < primorialSurplus n := (by positivity : (0 : ℝ) < 1 / 2 ^ (L + 1)).trans_le hlo
  have h₁ := Real.log_le_log (by positivity : 0 < 1 / (2 : ℝ) ^ (L + 1)) hlo
  have h₂ := Real.log_le_log hs (hhi.le.trans (div_le_div_of_nonneg_right htail (by positivity)))
  rw [Real.log_div (by positivity) (by positivity), Real.log_one, Real.log_pow] at h₁
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow, Real.log_pow, Real.log_pow] at h₂
  push_cast at h₁ h₂
  change (L : ℝ) - (7 + 4 * log p / log 2) ≤ _ ∧ _ ≤ (L : ℝ) + 1
  constructor
  · apply (le_div_iff₀ hlog).2
    field_simp at *
    linarith
  · apply (div_le_iff₀ hlog).2
    linarith

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.primorialBounds_proof
