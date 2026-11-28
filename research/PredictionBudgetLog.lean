/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PredictionBudget
import RokickiConstantPNT.OddPeriodApproximation
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Logarithmic rate of the sharp prediction budget -/

open Filter Finset Real Asymptotics
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

private theorem tendsto_neg_log_optimalError :
    Tendsto (fun n : ℕ ↦ -log (optimalError n) / n) atTop (𝓝 (log 2)) := by
  have h := tendsto_abs_rokickiConstant_sub_round_div_mul_two_pow_rpow_inv
    (q := 1) (m := 1) (by decide) (by decide)
  have he (n : ℕ) : optimalError n =
      |rokickiConstant - round (2 ^ n * rokickiConstant) / (2 ^ n : ℝ)| := by
    have hx : (0 : ℝ) < 2 ^ n := by positivity
    have hsub : rokickiConstant - round (2 ^ n * rokickiConstant) / (2 ^ n : ℝ) =
        (2 ^ n * rokickiConstant - round (2 ^ n * rokickiConstant)) / (2 ^ n : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hx.ne']
    rw [hsub, abs_div, abs_of_pos hx, abs_sub_round_eq_min, fract_two_pow_mul_rokickiConstant]
    simp only [optimalError, div_eq_mul_inv, one_mul, inv_pow]
    ring
  simp only [Nat.cast_one, one_mul, ← he] at h
  have ht := (h.log (by norm_num)).neg
  rw [one_div, log_inv, neg_neg] at ht
  refine ht.congr fun n ↦ ?_
  have hb := binaryTail_rokickiDigit_mem_Ioo n
  have hp : 0 < optimalError n := by
    unfold optimalError
    exact mul_pos (by positivity) (lt_min hb.1 (sub_pos.mpr hb.2))
  rw [log_rpow hp]
  ring

private theorem two_mul_primorial_nth_succ (n : ℕ) :
    primorial (Nat.nth Nat.Prime n) = 2 * ∏ k ∈ range n, oddPrime k := by
  induction n with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ n ih =>
    have hset (i : ℕ) : (Nat.nth Nat.Prime i).primesLE =
        (range (Nat.nth Nat.Prime (i+1))).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, mem_filter, mem_range]
      constructor
      · rintro ⟨hp,hpp⟩
        exact ⟨hp.trans_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) i.lt_succ_self),hpp⟩
      · rintro ⟨hp,hpp⟩
        exact ⟨Nat.le_nth_of_lt_nth_succ hp hpp,hpp⟩
    rw [primorial_eq_prod_primesLE, hset,
      Nat.filter_range_nth_eq_insert_of_infinite Nat.infinite_setOfPred_prime,
      ← hset n, prod_insert, ← primorial_eq_prod_primesLE, ih, prod_range_succ]
    · change _ = 2 * (_ * Nat.nth Nat.Prime (n+1))
      ac_rfl
    · exact fun h ↦ (Nat.mem_primesLE.mp h).1.not_gt
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) n.lt_succ_self)

private theorem tendsto_log_cost_div_nth :
    Tendsto (fun n : ℕ ↦ log (modulusCost n) / Nat.nth Nat.Prime n) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono
    Nat.infinite_setOfPred_prime).tendsto_atTop
  have h := Nat.tendsto_log_primorial_div_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hc : Tendsto (fun n : ℕ ↦ log 2 / (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  refine (by simpa using h.add hc : Tendsto (fun n : ℕ ↦
    log (primorial (Nat.nth Nat.Prime n)) / Nat.nth Nat.Prime n +
    log 2 / Nat.nth Nat.Prime n) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hcost : modulusCost n = 2 * primorial (Nat.nth Nat.Prime n) := by
    rw [modulusCost, ite_eq_right hn, two_mul_primorial_nth_succ]; ring
  rw [hcost, Nat.cast_mul, Nat.cast_two, log_mul (by norm_num)
    (by exact_mod_cast (primorial_pos _).ne')]
  ring

private theorem tendsto_index_log_nth_div :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * log (Nat.nth Nat.Prime n) / Nat.nth Nat.Prime n)
      atTop (𝓝 1) := by
  have h := (tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl
    (Nat.coprime_zero_left 1 |>.mpr rfl) Nat.one_pos).comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  simp only [Nat.totient_one,Nat.cast_one,div_one] at h
  refine h.congr fun n ↦ ?_
  have hc (x : ℕ) : classCount 1 0 x = Nat.primeCounting' x := by
    rw [classCount, Nat.primeCounting', Nat.count_eq_card_filter_range]
    simp [Nat.mod_one]
  simp [hc]

/-- The error at the sharp modulus frontier has logarithmic rate `log 2`. -/
theorem logarithmicBudgetRate_proof : logarithmicBudgetRate := by
  classical
  intro e he
  let N (B : ℕ) := Nat.findGreatest (fun n ↦ modulusCost n ≤ B) B
  have hmax {B n : ℕ} (hn : modulusCost n ≤ B) : n ≤ N B :=
    Nat.le_findGreatest (modulusCost_strictMono.id_le n |>.trans hn) hn
  have hlo {B : ℕ} (hB : 0 < B) : modulusCost (N B) ≤ B :=
    Nat.findGreatest_spec (P := fun n ↦ modulusCost n ≤ B) (m := 0) (Nat.zero_le _)
      (by simpa [modulusCost] using (Nat.succ_le_of_lt hB))
  have hhi {B : ℕ} : B < modulusCost (N B + 1) :=
    lt_of_not_ge fun h ↦ (Nat.not_succ_le_self _) (hmax h)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop.2 fun n ↦ (eventually_ge_atTop (modulusCost n)).mono fun _ h ↦ hmax h
  have herror : ∀ᶠ B in atTop, e B = optimalError (N B) := by
    filter_upwards [eventually_gt_atTop 0] with B hB
    obtain ⟨n, hn, hn', hs⟩ := exactBudgetFrontier_proof B hB
    have heq : n = N B := le_antisymm (hmax hn) (by
      by_contra! h
      exact hn'.not_ge ((modulusCost_strictMono.monotone h).trans (hlo hB)))
    subst n
    have uniq {a b : ℝ} (ha : sharpBelow B a) (hb : sharpBelow B b) : a ≤ b := by
      by_contra! h
      obtain ⟨c,hbc,hca⟩ := exists_between h
      obtain ⟨m,hm,hmB,G,hG⟩ := hb.2
      obtain ⟨_,h1,h2⟩ := ((ha.1 m hm hmB G c hca).and (hG.eventually_lt_const hbc)).exists
      exact h1.not_ge h2.le
    exact le_antisymm (uniq (he B hB) hs) (uniq hs (he B hB))
  let p (B : ℕ) : ℝ := Nat.nth Nat.Prime (N B)
  have hp : Tendsto p atTop atTop := tendsto_natCast_atTop_atTop.comp
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp hN)
  have hp_pos (B : ℕ) : 0 < p B := by
    dsimp [p]
    exact_mod_cast (Nat.prime_nth_prime (N B)).pos
  have hnext : Tendsto (fun n : ℕ ↦ log (modulusCost (n+1)) / Nat.nth Nat.Prime n)
      atTop (𝓝 1) := by
    have hr := isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ show (Nat.nth Nat.Prime n : ℝ) ≠ 0 by
        exact_mod_cast (Nat.prime_nth_prime n).ne_zero) |>.mp Nat.isEquivalent_nth_prime_succ
    refine (by simpa using
      (tendsto_log_cost_div_nth.comp (tendsto_add_atTop_nat 1)).mul hr :
      Tendsto (fun n : ℕ ↦ log (modulusCost (n+1)) / Nat.nth Nat.Prime (n+1) *
        ((Nat.nth Nat.Prime (n+1) : ℝ) / Nat.nth Nat.Prime n)) atTop (𝓝 1)).congr fun n ↦ ?_
    have h : (Nat.nth Nat.Prime (n+1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_nth_prime (n+1)).ne_zero
    field_simp
  have hbudget : Tendsto (fun B : ℕ ↦ log B / p B) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_log_cost_div_nth.comp hN) (hnext.comp hN)
    · filter_upwards [eventually_gt_atTop 0] with B hB
      exact div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast modulusCost_pos (N B)) (by exact_mod_cast hlo hB))
        (hp_pos B).le
    · filter_upwards [eventually_gt_atTop 0] with B hB
      exact div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast hB) (by exact_mod_cast (hhi (B := B)).le))
        (hp_pos B).le
  have hlog : Tendsto (fun B : ℕ ↦ log (log B) / log (p B)) atTop (𝓝 1) := by
    have h := (isEquivalent_iff_tendsto_one (hp.eventually_ne_atTop 0)).2 hbudget
    exact (isEquivalent_iff_tendsto_one ((tendsto_log_atTop.comp hp).eventually_ne_atTop 0)).1
      (h.log hp)
  have hfirst : Tendsto (fun B : ℕ ↦ -log (e B) / N B) atTop (𝓝 (log 2)) :=
    (tendsto_neg_log_optimalError.comp hN).congr'
      (herror.mono fun _ h ↦ by simp [h])
  have hindex : Tendsto (fun B : ℕ ↦ (N B : ℝ) * log (p B) / p B) atTop (𝓝 1) :=
    tendsto_index_log_nth_div.comp hN
  have hprod := ((hfirst.mul hindex).mul hlog).div hbudget (by norm_num)
  simp only [mul_one, div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hp.eventually_gt_atTop 1,
    eventually_gt_atTop 1] with B hn hp' hB
  have hn' : (N B : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp₀ := (hp_pos B).ne'
  have hl := (log_pos hp').ne'
  have hB' : 1 < (B : ℝ) := by exact_mod_cast hB
  have hbl := (log_pos hB').ne'
  change (-log (e B) / N B * ((N B : ℝ) * log (p B) / p B) *
    (log (log B) / log (p B))) / (log B / p B) = _
  field_simp

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.logarithmicBudgetRate_proof
