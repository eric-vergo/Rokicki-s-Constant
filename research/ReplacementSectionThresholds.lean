/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.ReplacementSectionFamily
import RokickiConstantPNT.DigitDensity

/-! # The sharp truncation error of replacements displaced by at most the index

Let `x` be strictly increasing with `pₙ ≤ xₙ ≤ pₙ + n`, and let `mₖ` be the number of its terms
below `2 ^ k` (`threshold x k`). The prime number theorem gives `mₖ ∼ π(2 ^ k)` and
`mₖ₊₁ - mₖ - k → ∞`. With the general remainder estimate this proves that the error of the
`k`-bit section is asymptotic to `2 ^ k / 2 ^ mₖ`. Combined with the independent-sections
construction, a single sequence with a rational weighted sum has sections from two bits on that
are jointly independent with `1`, and whose truncation errors have this sharp asymptotic.

The counting function here is `Nat.count Nat.Prime X`, the number of primes below `X`.
-/

open Filter Real
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

/-- A single rational-sum witness with displacement at most `min (h n) n`, sections independent
with `1`, and the sharp truncation asymptotic. -/
def rationalLimitIndependentSharpSections : Prop := ∀ (N : ℕ) (h : ℕ → ℕ),
  Tendsto h atTop atTop → ∃ (q : ℚ) (x : ℕ → ℕ), respects x 4 (N + 1) (fun n ↦ min (h n) n) ∧
    hasValue x q ∧
    (LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 fun k ↦ replacementSection x (k + 2)) ∧
    Tendsto (replacementSection x) atTop (𝓝 (q : ℝ)) ∧
    Tendsto (fun k ↦ ((q : ℝ) - replacementSection x k) / (2 ^ k / 2 ^ threshold x k)) atTop
      (𝓝 1)

/-- A sequence never below the primes has at most `π(2 ^ k)` terms below `2 ^ k`. -/
theorem threshold_le_count {x : ℕ → ℕ} (hx : ∀ n, p n ≤ x n) (k : ℕ) :
    threshold x k ≤ Nat.count Nat.Prime (2 ^ k) := by
  have h := Nat.le_nth_count (p := Nat.Prime) (Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨q, hq', by omega⟩) (2 ^ k)
  exact Nat.sInf_le (show _ ∈ {n | 2 ^ k ≤ x n} from h.trans (hx _))

/-- A strictly increasing sequence displaced by at most the index has at least
`π(2 ^ k - π(2 ^ k))` terms below `2 ^ k`. -/
theorem count_le_threshold {x : ℕ → ℕ} (hx : StrictMono x) (hb : ∀ n, x n ≤ p n + n) (k : ℕ) :
    Nat.count Nat.Prime (2 ^ k - Nat.count Nat.Prime (2 ^ k)) ≤ threshold x k := by
  obtain ⟨h₁, -, -⟩ := threshold_spec hx k
  generalize threshold x k = n at h₁ ⊢
  by_contra hlt
  have hp : p n < 2 ^ k - Nat.count Nat.Prime (2 ^ k) := Nat.nth_lt_of_lt_count (not_le.1 hlt)
  have hc := Nat.count_monotone Nat.Prime (Nat.sub_le (2 ^ k) (Nat.count Nat.Prime (2 ^ k)))
  have hcle := Nat.count_le Nat.Prime (n := 2 ^ k)
  have := hb n
  omega

/-- The prime number theorem for the count of primes below `X`: `π(X) log X / X → 1`. -/
theorem tendsto_count_mul_log_div :
    Tendsto (fun X : ℕ ↦ (Nat.count Nat.Prime X : ℝ) * log X / X) atTop (𝓝 1) := by
  have h := PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl
    (Nat.coprime_zero_left 1 |>.mpr rfl) one_pos
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  refine h.congr fun X ↦ ?_
  rw [Nat.count_eq_card_filter_range, PNT.classCount]
  simp [Nat.mod_one]

/-- The primes have zero natural density. -/
theorem tendsto_count_div :
    Tendsto (fun X : ℕ ↦ (Nat.count Nat.Prime X : ℝ) / X) atTop (𝓝 0) := by
  have hl : Tendsto (fun X : ℕ ↦ log (X : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (tendsto_count_mul_log_div.div_atTop hl).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hL : log (X : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < X by omega))).ne'
  rw [mul_div_right_comm, mul_div_cancel_right₀ _ hL]

/-- `π(2 ^ k) k / 2 ^ k → 1 / log 2`. -/
private theorem tendsto_count_two_pow :
    Tendsto (fun k : ℕ ↦ (Nat.count Nat.Prime (2 ^ k) : ℝ) * k / 2 ^ k) atTop
      (𝓝 (1 / log 2)) := by
  have h := (tendsto_count_mul_log_div.comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two)).div_const (log 2)
  have hl : log (2 : ℝ) ≠ 0 := (log_pos one_lt_two).ne'
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply]
  push_cast
  rw [log_pow]
  field_simp

private theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

private theorem tendsto_two_pow_div : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k / k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4] with k hk
  have h : ((k ^ 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow hk
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  push_cast at h
  rw [le_div_iff₀ hk₀]
  nlinarith

/-- `π(2 ^ (k + 1) - π(2 ^ (k + 1))) k / 2 ^ k → 2 / log 2`. -/
private theorem tendsto_count_two_pow_sub :
    Tendsto (fun k : ℕ ↦ (Nat.count Nat.Prime (2 ^ (k + 1) - Nat.count Nat.Prime (2 ^ (k + 1))) :
      ℝ) * k / 2 ^ k) atTop (𝓝 (2 / log 2)) := by
  set Y : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) with hY_def
  set Z : ℕ → ℕ := fun k ↦ Y k - Nat.count Nat.Prime (Y k) with hZ_def
  have hY : Tendsto Y atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hYc (k : ℕ) : (Y k : ℝ) = 2 * 2 ^ k := by
    simp only [hY_def]
    push_cast
    ring
  have hZY : Tendsto (fun k ↦ (Z k : ℝ) / Y k) atTop (𝓝 1) := by
    have h := (tendsto_count_div.comp hY).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun k ↦ ?_
    have hYk : (Y k : ℝ) ≠ 0 := by rw [hYc]; positivity
    simp only [Function.comp_apply, hZ_def]
    rw [Nat.cast_sub (Nat.count_le _), sub_div, div_self hYk]
  have hZ : Tendsto Z atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℕ)) one_lt_two)
    filter_upwards [hZY.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    have hYk : (0 : ℝ) < Y k := by rw [hYc]; positivity
    rw [lt_div_iff₀ hYk, hYc] at hk
    have : ((2 ^ k : ℕ) : ℝ) ≤ Z k := by
      push_cast
      linarith
    exact_mod_cast this
  have hlog : Tendsto (fun k : ℕ ↦ log (Z k) / k) atTop (𝓝 (log 2)) := by
    have h₁ : Tendsto (fun k : ℕ ↦ log ((Z k : ℝ) / Y k) / k) atTop (𝓝 0) := by
      have h := (continuousAt_log one_ne_zero).tendsto.comp hZY
      rw [log_one] at h
      exact h.div_atTop tendsto_natCast_atTop_atTop
    have h₂ : Tendsto (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) * log 2) atTop (𝓝 (log 2)) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat.const_add 1).mul_const (log 2)
      rwa [add_zero, one_mul] at h
    have h := h₁.add h₂
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hZ.eventually (eventually_ge_atTop 1)] with k hk hZk
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hZ₀ : (Z k : ℝ) ≠ 0 := by exact_mod_cast (show Z k ≠ 0 by omega)
    have hY₀ : (Y k : ℝ) ≠ 0 := by rw [hYc]; positivity
    rw [log_div hZ₀ hY₀, hYc, log_mul two_ne_zero (by positivity), log_pow]
    field_simp
    ring
  have hc := tendsto_count_mul_log_div.comp hZ
  have hl₂ : log (2 : ℝ) ≠ 0 := (log_pos one_lt_two).ne'
  have h := ((hc.mul hZY).const_mul 2).div hlog hl₂
  rw [mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hZ.eventually (eventually_ge_atTop 2)] with k hk hZk
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hZ₀ : (Z k : ℝ) ≠ 0 := by exact_mod_cast (show Z k ≠ 0 by omega)
  have hL : log (Z k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < Z k by omega))).ne'
  change 2 * ((Nat.count Nat.Prime (Z k) : ℝ) * log (Z k) / Z k * (Z k / Y k)) /
    (log (Z k) / k) = (Nat.count Nat.Prime (Z k) : ℝ) * k / 2 ^ k
  rw [hYc]
  field_simp

private theorem cast_sub_sub_le (a b c : ℕ) : (a : ℝ) - b - c ≤ ((a - b - c : ℕ) : ℝ) := by
  rcases le_total (b + c) a with h | h
  · rw [Nat.sub_sub, Nat.cast_sub h]
    push_cast
    linarith
  · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b + c := by exact_mod_cast h
    push_cast
    linarith

/-- **The thresholds separate**: `mₖ₊₁ - mₖ - k → ∞`. -/
theorem tendsto_threshold_gap {x : ℕ → ℕ} (hx : StrictMono x)
    (hb : ∀ n, p n ≤ x n ∧ x n ≤ p n + n) :
    Tendsto (fun k ↦ threshold x (k + 1) - threshold x k - k) atTop atTop := by
  have hk2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * k / 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).congr fun k ↦ by rw [sq]
  have hlim := (tendsto_count_two_pow_sub.sub tendsto_count_two_pow).sub hk2
  have hl : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hpos : (0 : ℝ) < 2 / log 2 - 1 / log 2 - 0 := by
    rw [sub_zero, ← sub_div]
    norm_num
    exact hl
  have hu := (hlim.pos_mul_atTop hpos tendsto_two_pow_div).congr' (f₂ := fun k : ℕ ↦
    ((Nat.count Nat.Prime (2 ^ (k + 1) - Nat.count Nat.Prime (2 ^ (k + 1))) : ℕ) : ℝ) -
      (Nat.count Nat.Prime (2 ^ k) : ℝ) - k) (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp)
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun k ↦ ?_) hu)
  have h₁ := count_le_threshold hx (fun n ↦ (hb n).2) (k + 1)
  have h₂ := threshold_le_count (fun n ↦ (hb n).1) k
  refine (cast_sub_sub_le _ _ _).trans ?_
  exact_mod_cast (by omega)

/-- **The thresholds follow the prime count**: `mₖ / π(2 ^ k) → 1`. -/
theorem tendsto_threshold_div_count {x : ℕ → ℕ} (hx : StrictMono x)
    (hb : ∀ n, p n ≤ x n ∧ x n ≤ p n + n) :
    Tendsto (fun k ↦ (threshold x k : ℝ) / Nat.count Nat.Prime (2 ^ k)) atTop (𝓝 1) := by
  have hl : log (2 : ℝ) ≠ 0 := (log_pos one_lt_two).ne'
  have h₂ : Tendsto (fun j : ℕ ↦ (Nat.count Nat.Prime (2 ^ (j + 1)) : ℝ) * j / 2 ^ j) atTop
      (𝓝 (2 / log 2)) := by
    have h := (tendsto_count_two_pow.comp (tendsto_add_atTop_nat 1)).mul
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul 2)
    rw [mul_one, one_div_mul_eq_div] at h
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    field_simp
    ring
  have hlow := tendsto_count_two_pow_sub.div h₂ (by positivity)
  rw [div_self (by positivity)] at hlow
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1, h₂.eventually (lt_mem_nhds (by positivity))]
      with j hj hj₂
    have hj₀ : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hc : (0 : ℝ) < Nat.count Nat.Prime (2 ^ (j + 1)) := by
      by_contra hc
      have : (Nat.count Nat.Prime (2 ^ (j + 1)) : ℝ) = 0 :=
        le_antisymm (not_lt.1 hc) (by positivity)
      rw [this, zero_mul, zero_div] at hj₂
      exact lt_irrefl _ hj₂
  · have h := count_le_threshold hx (fun n ↦ (hb n).2) (j + 1)
    have h' : (Nat.count Nat.Prime (2 ^ (j + 1) - Nat.count Nat.Prime (2 ^ (j + 1))) : ℝ) ≤
        threshold x (j + 1) := by exact_mod_cast h
    calc _ = (Nat.count Nat.Prime (2 ^ (j + 1) - Nat.count Nat.Prime (2 ^ (j + 1))) : ℝ) /
          Nat.count Nat.Prime (2 ^ (j + 1)) := by
          simp only [Pi.div_apply]
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h' hc.le
  · have h : (threshold x (j + 1) : ℝ) ≤ Nat.count Nat.Prime (2 ^ (j + 1)) := by
      exact_mod_cast threshold_le_count (fun n ↦ (hb n).1) (j + 1)
    exact (div_le_one hc).2 h

/-- A sequence displaced by at most the index from the primes grows at most quadratically. -/
private theorem le_mul_sq {x : ℕ → ℕ} (hb : ∀ n, x n ≤ p n + n) (n : ℕ) :
    (x n : ℝ) ≤ 65 * (n + 1) ^ 2 := by
  have hp : (p n : ℝ) ≤ 64 * (n + 1) ^ 2 := by
    rcases n with _ | j
    · simp [p, Nat.nth_prime_zero_eq_two]
      norm_num
    · have h := ErdosPrimeSeries.oddPrime_le_sq j
      change (oddPrime j : ℝ) ≤ _
      push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h : (x n : ℝ) ≤ p n + n := by exact_mod_cast hb n
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Sharp truncation asymptotic for displacements at most the index.** -/
theorem tendsto_sub_replacementSection_div_of_le_add {x : ℕ → ℕ} {v : ℝ} (hx : StrictMono x)
    (hb : ∀ n, p n ≤ x n ∧ x n ≤ p n + n) (hv : hasValue x v) :
    Tendsto (fun k ↦ (v - replacementSection x k) / (2 ^ k / 2 ^ threshold x k)) atTop
      (𝓝 1) :=
  tendsto_sub_replacementSection_div hx hv (le_mul_sq fun n ↦ (hb n).2)
    (tendsto_threshold_gap hx hb)

/-- Transfer prime-section independence to a single replacement with rational limit and the
sharp truncation asymptotic. -/
theorem rationalLimitIndependentSharpSections_of_primeSections
    (hprime : LinearIndependent ℚ fun o : Option ℕ ↦
      o.elim 1 fun k ↦ ErdosPrimeSeries.bitSection (k + 2)) :
    rationalLimitIndependentSharpSections := by
  intro N h hh
  have hh' : Tendsto (fun n ↦ min (h n) n) atTop atTop :=
    tendsto_atTop.2 fun b ↦ ((tendsto_atTop.1 hh b).and (eventually_ge_atTop b)).mono
      fun n hn ↦ le_min hn.1 hn.2
  obtain ⟨q, x, hx, hq, hli, hlim⟩ :=
    rationalLimitIndependentSections_of_primeSections hprime N _ hh'
  exact ⟨q, x, hx, hq, hli, hlim, tendsto_sub_replacementSection_div_of_le_add hx.1.1
    (fun n ↦ ⟨(hx.2.1 n).1, (hx.2.1 n).2.trans (Nat.add_le_add_left (min_le_right _ _) _)⟩) hq⟩

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.tendsto_threshold_div_count
#print axioms RokickiConstant.ErdosResidueTargets.tendsto_threshold_gap
#print axioms RokickiConstant.ErdosResidueTargets.tendsto_sub_replacementSection_div_of_le_add
#print axioms
  RokickiConstant.ErdosResidueTargets.rationalLimitIndependentSharpSections_of_primeSections
