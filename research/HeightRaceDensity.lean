/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.HeightRaceTargets
import RokickiConstantPNT.DigitDensity
import RokickiConstant.General.Diophantine

/-! # Prime-density normalization at a prime and at twice that prime -/

open Filter Real Topology Finset
namespace RokickiConstant.Stammer

open MarkedMoments

theorem height_contained (h : heightDeficit) :
    ∀ᶠ n : ℕ in atTop, 2 * oddPrime n ≤ oddPrime (2*n) := by
  filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually (h.eventually_ge_atTop 4)]
    with n hn
  rw [primeCounting_oddPrime] at hn
  by_contra! hlt
  have hπ := Nat.monotone_primeCounting hlt.le
  rw [primeCounting_oddPrime] at hπ
  have ht : ((2*n+2 : ℕ) : ℝ) ≤ (2*oddPrime n).primeCounting := by exact_mod_cast hπ
  push_cast at hn ht
  linarith

private theorem strict_prime_density :
    Tendsto (fun x : ℕ ↦ (Nat.count Nat.Prime x : ℝ) * log x / x) atTop (𝓝 1) := by
  have h := PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (by decide) one_pos
  simpa [PNT.classCount, Nat.count_eq_card_filter_range, Nat.mod_one] using h

private theorem interval_card (x : ℕ) :
    ((intervalPrimes x (2*x)).card : ℝ) =
      (Nat.count Nat.Prime (2*x) : ℝ) - Nat.count Nat.Prime x := by
  simp only [intervalPrimes, Nat.count_eq_card_filter_range, ← sum_boole]
  rw [sum_Ico_eq_sub _ (by omega)]

theorem height_interval_density :
    Tendsto (fun x : ℕ ↦ (intervalPrimes x (2*x)).card * log x / x) atTop (𝓝 1) := by
  have hd : Tendsto (fun x : ℕ ↦ 2*x) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  have h₀ : Tendsto (fun x : ℕ ↦ log 2 / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₁ := (strict_prime_density.comp hd).const_mul 2
  have h₂ := (h₁.div ((tendsto_const_nhds (x := (1 : ℝ))).add h₀)
    (by norm_num)).sub strict_prime_density
  norm_num at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x from hx)
  have hl := log_pos hx'
  have hl' : 0 < log 2 + log x := add_pos (log_pos (by norm_num)) hl
  rw [interval_card]
  rw [log_mul (by norm_num) (by positivity)]
  field_simp
  ring

theorem height_index_density :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * log (oddPrime n) / oddPrime n) atTop (𝓝 1) := by
  have h := (strict_prime_density.comp oddPrime_strictMono.tendsto_atTop).mul
    (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [one_mul] at h
  refine h.congr fun n ↦ ?_
  dsimp
  rw [oddPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem height_mainScale :
    Tendsto (fun n ↦ mainScale n (oddPrime n) (2*oddPrime n) * log (oddPrime n))
      atTop (𝓝 1) := by
  have h := (height_interval_density.comp oddPrime_strictMono.tendsto_atTop).pow 2
  have hd := h.div height_index_density one_ne_zero
  rw [one_pow,div_one] at hd
  refine hd.congr fun n ↦ ?_
  have hp : (1 : ℝ) < oddPrime n := by exact_mod_cast (prime_oddPrime n).one_lt
  have hl := log_pos hp
  unfold mainScale testScale
  dsimp
  rw [show 2 * oddPrime n - oddPrime n = oddPrime n by omega]
  by_cases hn : n = 0
  · simp [hn]
  field_simp

end RokickiConstant.Stammer
