/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.ErdosResidueTargets
import RokickiConstant.General.ErdosSectionIndependence

/-! # Independent sections, nearby intervals and truncation errors of replacement sequences

Write `S` for the series of Erdős problem 251 and `p` for the primes, `p 0 = 2`.

* A single replacement sequence with a rational weighted sum can keep all of its finite-bit
  sections from two bits on jointly linearly independent over `ℚ` together with `1`, given the
  same statement for the actual primes (`rationalLimitIndependentSections_of_primeSections`).
* With the allowance `min (h n) n` every attained sum lies in `[S, S + (N + 1) / 2 ^ N]`, and a
  nondegenerate closed interval of attained sums lies strictly above `S` inside it
  (`intervalNearPrimeSum_proof`).
* For a strictly increasing sequence with a convergent weighted sum, the error of the `k`-bit
  section is `2 ^ k / 2 ^ mₖ` up to a remainder controlled by the terms from `mₖ₊₁` on, where `mₖ`
  is the number of terms below `2 ^ k` (`sub_replacementSection_eq`), and it is asymptotic to
  `2 ^ k / 2 ^ mₖ` under a quadratic growth bound and a gap condition on the thresholds
  (`tendsto_sub_replacementSection_div`).
-/

open Filter Set
open scoped Topology

namespace RokickiConstant.ErdosResidueTargets

/-- A single rational-sum witness whose sections from two bits on are jointly independent with
`1` over `ℚ`. -/
def rationalLimitIndependentSections : Prop := ∀ (N : ℕ) (h : ℕ → ℕ), Tendsto h atTop atTop →
  ∃ (q : ℚ) (x : ℕ → ℕ), respects x 4 (N + 1) h ∧ hasValue x q ∧
    (LinearIndependent ℚ fun o : Option ℕ ↦ o.elim 1 fun k ↦ replacementSection x (k + 2)) ∧
    Tendsto (replacementSection x) atTop (𝓝 (q : ℝ))

/-- With the allowance `min (h n) n`, a nondegenerate closed interval of attained sums lies
strictly above `S` and at most `(N + 1) / 2 ^ N` above it, for every prescribed prefix `N`. -/
def intervalNearPrimeSum : Prop := ∀ M N : ℕ, 0 < M → ∀ h : ℕ → ℕ, Tendsto h atTop atTop →
  ∃ a b : ℝ, ErdosPrimeSeries.primeSeries < a ∧ a < b ∧
    b ≤ ErdosPrimeSeries.primeSeries + (N + 1) / 2 ^ N ∧
    ∀ v ∈ Icc a b, ∃ x : ℕ → ℕ, respects x M N (fun n ↦ min (h n) n) ∧ hasValue x v

/-- The number of terms below `2 ^ k` of a strictly increasing sequence: the least index of a
term at least `2 ^ k`. -/
noncomputable def threshold (x : ℕ → ℕ) (k : ℕ) : ℕ := sInf {n | 2 ^ k ≤ x n}

/-- A series supported from `N` on sums to its shifted tail. -/
private theorem hasSum_ite_le {f : ℕ → ℝ} (N : ℕ) (hf : Summable fun n ↦ f (n + N)) :
    HasSum (fun n ↦ if N ≤ n then f n else 0) (∑' n, f (n + N)) := by
  refine (hasSum_nat_add_iff' N).1 ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [not_le.2 (Finset.mem_range.1 hi)], sub_zero]
  simpa using hf.hasSum

/-- The tail `∑_{n ≥ N} n / 2 ^ (n + 1)` equals `(N + 1) / 2 ^ N`. -/
theorem hasSum_indicator_div_two_pow (N : ℕ) :
    HasSum (fun n : ℕ ↦ if N ≤ n then (n : ℝ) / 2 ^ (n + 1) else 0) ((N + 1) / 2 ^ N) := by
  have h₁ : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 / 2) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
    rwa [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num] at h
  have h := (h₁.add (hasSum_geometric_two.mul_left (N : ℝ))).div_const (2 ^ (N + 1))
  have hval : (2 + (N : ℝ) * 2) / 2 ^ (N + 1) = (N + 1) / 2 ^ N := by
    rw [div_eq_div_iff (by positivity) (by positivity), pow_succ]
    ring
  rw [hval] at h
  have ht : HasSum (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) / 2 ^ (n + N + 1)) ((N + 1) / 2 ^ N) :=
    h.congr_fun fun n ↦ by
      push_cast
      rw [← add_mul, one_div_pow, mul_one_div, div_div, ← pow_add, Nat.add_assoc]
  rw [← ht.tsum_eq]
  exact hasSum_ite_le (f := fun n : ℕ ↦ (n : ℝ) / 2 ^ (n + 1)) N ht.summable

/-- A sequence agreeing with the primes before `N`, never below them and displaced by at most
the index has its weighted sum in `[S, S + (N + 1) / 2 ^ N]`. -/
theorem mem_Icc_of_hasValue {x : ℕ → ℕ} {N : ℕ} {v : ℝ} (hN : ∀ n < N, x n = p n)
    (hx : ∀ n, p n ≤ x n ∧ x n ≤ p n + n) (hv : hasValue x v) :
    v ∈ Icc ErdosPrimeSeries.primeSeries (ErdosPrimeSeries.primeSeries + (N + 1) / 2 ^ N) := by
  have hd := hv.sub ErdosPrimeSeries.hasSum_primeSeries
  have h₀ (n : ℕ) : (0 : ℝ) ≤ (x n : ℝ) / 2 ^ (n + 1) - (p n : ℝ) / 2 ^ (n + 1) := by
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.2 (by exact_mod_cast (hx n).1)) (by positivity)
  have h₁ (n : ℕ) : (x n : ℝ) / 2 ^ (n + 1) - (p n : ℝ) / 2 ^ (n + 1) ≤
      if N ≤ n then (n : ℝ) / 2 ^ (n + 1) else 0 := by
    split_ifs with h
    · rw [← sub_div]
      have : (x n : ℝ) ≤ p n + n := by exact_mod_cast (hx n).2
      gcongr
      linarith
    · rw [hN n (by omega), sub_self]
  constructor
  · linarith [hasSum_le h₀ hasSum_zero hd]
  · linarith [hasSum_le h₁ hd (hasSum_indicator_div_two_pow N)]

/-- Closed intervals of attained sums lie strictly above `S`, within `(N + 1) / 2 ^ N`. -/
theorem intervalNearPrimeSum_proof : intervalNearPrimeSum := by
  intro M N hM h hh
  have hh' : Tendsto (fun n ↦ min (h n) n) atTop atTop :=
    tendsto_atTop.2 fun b ↦ ((tendsto_atTop.1 hh b).and (eventually_ge_atTop b)).mono
      fun n hn ↦ le_min hn.1 hn.2
  obtain ⟨a, b, hab, hv⟩ := intervalWithAllResidues_proof M N hM _ hh'
  have hmem (w : ℝ) (hw : w ∈ Icc a b) : w ∈ Icc ErdosPrimeSeries.primeSeries
      (ErdosPrimeSeries.primeSeries + (N + 1) / 2 ^ N) := by
    obtain ⟨x, hx, hxw⟩ := hv w hw
    exact mem_Icc_of_hasValue hx.1.2.1 (fun n ↦ ⟨(hx.2.1 n).1,
      (hx.2.1 n).2.trans (Nat.add_le_add_left (min_le_right _ _) _)⟩) hxw
  have ha := hmem a ⟨le_rfl, hab.le⟩
  have hb := hmem b ⟨hab.le, le_rfl⟩
  exact ⟨(a + b) / 2, b, by linarith [ha.1], by linarith, hb.2,
    fun v hv' ↦ hv v ⟨by linarith [hv'.1], hv'.2⟩⟩

/-- Transfer prime-section independence to a single replacement with rational limit. -/
theorem rationalLimitIndependentSections_of_primeSections
    (hprime : LinearIndependent ℚ fun o : Option ℕ ↦
      o.elim 1 fun k ↦ ErdosPrimeSeries.bitSection (k + 2)) :
    rationalLimitIndependentSections := by
  intro N h hh
  obtain ⟨q, x, hx, hsum⟩ := exists_rational_translate (N := N + 1) (by decide : 0 < 4) hh 0
  rw [add_zero] at hsum
  refine ⟨q, x, hx, hsum, ?_, tendsto_replacementSection hsum⟩
  refine linearIndependent_option_elim_of_exists_rat hprime fun k ↦ ?_
  obtain ⟨z, d, he⟩ := dyadicSectionShift_proof x (k + 2) (hx.2.2 _ (by positivity))
  exact ⟨z / 2 ^ d, by rw [he]; push_cast; ring⟩

/-- The threshold of a strictly increasing sequence is attained, every earlier term lies below
`2 ^ k`, and the threshold is at most `2 ^ k`. -/
theorem threshold_spec {x : ℕ → ℕ} (hx : StrictMono x) (k : ℕ) :
    2 ^ k ≤ x (threshold x k) ∧ (∀ n < threshold x k, x n < 2 ^ k) ∧ threshold x k ≤ 2 ^ k := by
  have hne : 2 ^ k ∈ {n | 2 ^ k ≤ x n} := hx.le_apply
  refine ⟨Nat.sInf_mem ⟨_, hne⟩, fun n hn ↦ ?_, Nat.sInf_le hne⟩
  by_contra h
  exact absurd (Nat.sInf_le (show n ∈ {n | 2 ^ k ≤ x n} from not_lt.1 h)) (not_le.2 hn)

/-- A section of a sequence with first term below `2 ^ k` is the weighted sum of the residues of
all terms. -/
private theorem hasSum_mod {x : ℕ → ℕ} {v : ℝ} (hv : hasValue x v) {k : ℕ} (hk : x 0 < 2 ^ k) :
    HasSum (fun n ↦ ((x n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)) (replacementSection x k) := by
  have hs : Summable fun n ↦ ((x n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1) :=
    hv.summable.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.mod_le _ _) (by positivity)
  convert hs.hasSum using 1
  rw [hs.tsum_eq_zero_add, Nat.mod_eq_of_lt hk, replacementSection, ← tsum_div_const]
  congr 1
  · norm_num
  · exact tsum_congr fun n ↦ by rw [pow_succ (2 : ℝ) (n + 1), div_div]

/-- Removing the residue modulo `2 ^ k` from a term at least `2 ^ k` leaves one multiple of
`2 ^ k` and a remainder; below `2 ^ k` nothing is removed. -/
private theorem sub_mod_div_eq {x : ℕ → ℕ} (hx : StrictMono x) {k m : ℕ} (hm₁ : 2 ^ k ≤ x m)
    (hm₂ : ∀ n < m, x n < 2 ^ k) (n : ℕ) :
    (x n : ℝ) / 2 ^ (n + 1) - ((x n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1) =
      (if m ≤ n then (2 : ℝ) ^ k / 2 ^ (n + 1) else 0) +
        2 ^ k * ((x n / 2 ^ k - 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
  by_cases hn : m ≤ n
  · have h₁ : 1 ≤ x n / 2 ^ k :=
      (Nat.one_le_div_iff (by positivity)).2 (hm₁.trans (hx.monotone hn))
    obtain ⟨e, he⟩ : ∃ e, x n / 2 ^ k = e + 1 := ⟨x n / 2 ^ k - 1, by omega⟩
    have hdm : x n = 2 ^ k * (e + 1) + x n % 2 ^ k := he ▸ (Nat.div_add_mod _ _).symm
    have hreal : (x n : ℝ) = 2 ^ k * ((e : ℝ) + 1) + ((x n % 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hdm
    simp only [he, Nat.add_sub_cancel, hn, ↓reduceIte]
    rw [hreal]
    ring
  · have hlt := hm₂ n (not_le.1 hn)
    simp [hn, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

/-- **Exact truncation error.** For a strictly increasing sequence with weighted sum `v` and
`x 0 < 2 ^ k`, the error of the `k`-bit section is `2 ^ k / 2 ^ mₖ` plus a remainder between `0`
and the weighted tail from `mₖ₊₁` on. -/
theorem sub_replacementSection_eq {x : ℕ → ℕ} {v : ℝ} (hx : StrictMono x) (hv : hasValue x v)
    {k : ℕ} (hk : x 0 < 2 ^ k) :
    ∃ R : ℝ, v - replacementSection x k = 2 ^ k / 2 ^ threshold x k + R ∧ 0 ≤ R ∧
      R ≤ ∑' n : ℕ, (x (n + threshold x (k + 1)) : ℝ) / 2 ^ (n + threshold x (k + 1) + 1) := by
  obtain ⟨hm₁, hm₂, -⟩ := threshold_spec hx k
  obtain ⟨-, hm₂', -⟩ := threshold_spec hx (k + 1)
  generalize threshold x k = m at hm₁ hm₂ ⊢
  generalize threshold x (k + 1) = m' at hm₂' ⊢
  have hpos : 0 < 2 ^ k := by positivity
  -- The remainder collects every multiple of `2 ^ k` beyond the first.
  set r : ℕ → ℝ := fun n ↦ 2 ^ k * ((x n / 2 ^ k - 1 : ℕ) : ℝ) / 2 ^ (n + 1) with hr_def
  have hsplit := sub_mod_div_eq hx hm₁ hm₂
  have hr₀ (n : ℕ) : 0 ≤ r n := by
    rw [hr_def]
    positivity
  have hr_le (n : ℕ) : r n ≤ (x n : ℝ) / 2 ^ (n + 1) := by
    have h : 2 ^ k * (x n / 2 ^ k - 1) ≤ x n :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hr : Summable r := hv.summable.of_nonneg_of_le hr₀ hr_le
  have hg : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ k / 2 ^ (n + m + 1)) (2 ^ k / 2 ^ m) :=
    (hasSum_geometric_two' ((2 : ℝ) ^ k / 2 ^ m)).congr_fun fun n ↦ by
      rw [div_div, div_div]
      congr 1
      ring
  have hA : HasSum (fun n ↦ if m ≤ n then (2 : ℝ) ^ k / 2 ^ (n + 1) else 0) (2 ^ k / 2 ^ m) :=
    hg.tsum_eq ▸ hasSum_ite_le (f := fun n : ℕ ↦ (2 : ℝ) ^ k / 2 ^ (n + 1)) m hg.summable
  have htot : v - replacementSection x k = 2 ^ k / 2 ^ m + ∑' n, r n :=
    (hv.sub (hasSum_mod hv hk)).unique ((hA.add hr.hasSum).congr_fun hsplit)
  refine ⟨∑' n, r n, htot, tsum_nonneg hr₀, ?_⟩
  have htail : HasSum (fun n ↦ if m' ≤ n then (x n : ℝ) / 2 ^ (n + 1) else 0)
      (∑' n : ℕ, (x (n + m') : ℝ) / 2 ^ (n + m' + 1)) :=
    hasSum_ite_le m' ((summable_nat_add_iff m').2 hv.summable)
  have hle (n : ℕ) : r n ≤ if m' ≤ n then (x n : ℝ) / 2 ^ (n + 1) else 0 := by
    by_cases hn : m' ≤ n
    · simp only [hn, ↓reduceIte]
      exact hr_le n
    · have hlt' : x n < 2 * 2 ^ k := by
        have := hm₂' n (not_le.1 hn)
        rwa [pow_succ, mul_comm] at this
      have hlt : x n / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).2 hlt'
      have h0 : x n / 2 ^ k - 1 = 0 := by omega
      simp only [hn, ↓reduceIte, hr_def, h0, Nat.cast_zero, mul_zero, zero_div, le_refl]
  exact hasSum_le hle hr.hasSum htail

/-- The weighted tail of a sequence bounded by `C (n + 1) ^ 2` from `M` on is at most
`C A (M + 1) ^ 2 / 2 ^ M`, with `A = ∑ (n + 1) ^ 2 / 2 ^ (n + 1)`. -/
private theorem tsum_tail_le {x : ℕ → ℕ} {C : ℝ} (hC : ∀ n, (x n : ℝ) ≤ C * (n + 1) ^ 2)
    (hs : Summable fun n : ℕ ↦ (x n : ℝ) / 2 ^ (n + 1)) (M : ℕ) :
    ∑' n : ℕ, (x (n + M) : ℝ) / 2 ^ (n + M + 1) ≤
      C * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 / 2 ^ (n + 1)) * ((M + 1) ^ 2 / 2 ^ M) := by
  have hC₀ : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hC 0)
  have hA : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / 2 ^ (n + 1) := by
    have h := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num))
    refine h.congr fun n ↦ ?_
    push_cast
    rw [one_div_pow, mul_one_div]
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine ((summable_nat_add_iff M).2 hs).tsum_le_tsum (fun n ↦ ?_)
    ((hA.mul_left C).mul_right _)
  have hle : ((n + M : ℕ) : ℝ) + 1 ≤ ((M : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  calc (x (n + M) : ℝ) / 2 ^ (n + M + 1) ≤ C * (((n + M : ℕ) : ℝ) + 1) ^ 2 / 2 ^ (n + M + 1) :=
        div_le_div_of_nonneg_right (hC _) (by positivity)
    _ ≤ C * (((M : ℝ) + 1) * ((n : ℝ) + 1)) ^ 2 / 2 ^ (n + M + 1) := by
        gcongr
    _ = C * (((n : ℝ) + 1) ^ 2 / 2 ^ (n + 1)) * ((M + 1) ^ 2 / 2 ^ M) := by
        rw [show n + M + 1 = n + 1 + M by ring, pow_add]
        field_simp

/-- **Sharp truncation asymptotic.** For a strictly increasing sequence with weighted sum `v`,
terms at most `C (n + 1) ^ 2`, and thresholds with `mₖ₊₁ - mₖ - k → ∞`, the error of the `k`-bit
section is asymptotic to `2 ^ k / 2 ^ mₖ`. -/
theorem tendsto_sub_replacementSection_div {x : ℕ → ℕ} {v C : ℝ} (hx : StrictMono x)
    (hv : hasValue x v) (hC : ∀ n, (x n : ℝ) ≤ C * (n + 1) ^ 2)
    (hgap : Tendsto (fun k ↦ threshold x (k + 1) - threshold x k - k) atTop atTop) :
    Tendsto (fun k ↦ (v - replacementSection x k) / (2 ^ k / 2 ^ threshold x k)) atTop
      (𝓝 1) := by
  set A := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 / 2 ^ (n + 1)
  have hC₀ : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hC 0)
  have hA₀ : 0 ≤ A := tsum_nonneg fun n ↦ by positivity
  have hup : Tendsto (fun k ↦ 1 + 16 * C * A * (1 / 2 : ℝ) ^
      (threshold x (k + 1) - threshold x k - k)) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp hgap).const_mul (16 * C * A) |>.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (x 0), hgap.eventually (eventually_ge_atTop 1)]
      with k hk hg
    have hk' : x 0 < 2 ^ k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hk)
    obtain ⟨R, hR, hR₀, hRle⟩ := sub_replacementSection_eq hx hv hk'
    have hd : (0 : ℝ) < 2 ^ k / 2 ^ threshold x k := by positivity
    rw [hR, add_div, div_self hd.ne']
  · simp only [le_add_iff_nonneg_right]
    positivity
  · set m := threshold x k
    set m' := threshold x (k + 1)
    set g := m' - m - k
    have hm' : m' = g + m + k := by omega
    have hm'le : (m' : ℝ) + 1 ≤ 4 * 2 ^ k := by
      have h := (threshold_spec hx (k + 1)).2.2
      have h' : (m' : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ] at h'
      linarith
    have htail := tsum_tail_le hC hv.summable m'
    gcongr 1 + ?_
    rw [div_le_iff₀ hd]
    calc R ≤ C * A * ((m' + 1) ^ 2 / 2 ^ m') := hRle.trans htail
      _ ≤ C * A * ((4 * 2 ^ k) ^ 2 / 2 ^ m') := by
          gcongr
      _ = 16 * C * A * (1 / 2) ^ g * (2 ^ k / 2 ^ m) := by
          rw [hm', pow_add, pow_add, one_div_pow]
          field_simp
          ring

end RokickiConstant.ErdosResidueTargets

#print axioms RokickiConstant.ErdosResidueTargets.intervalNearPrimeSum_proof
#print axioms RokickiConstant.ErdosResidueTargets.rationalLimitIndependentSections_of_primeSections
#print axioms RokickiConstant.ErdosResidueTargets.sub_replacementSection_eq
#print axioms RokickiConstant.ErdosResidueTargets.tendsto_sub_replacementSection_div
