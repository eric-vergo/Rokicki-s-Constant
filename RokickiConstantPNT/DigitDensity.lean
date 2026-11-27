/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.CharacterSums

/-! # Natural density of the Rokicki digits

The loss from replacing each logarithmic prime weight by the logarithm of the cutoff
is nonnegative on each residue class and bounded by the loss over all primes.
-/

open Filter Topology Finset Real

namespace RokickiConstant.PNT

/-- Number of primes below the strict cutoff in a fixed residue class. -/
def classCount (q a N : ℕ) : ℕ :=
  ((range N).filter fun p ↦ p.Prime ∧ p % q = a).card

private theorem tendsto_primeCounting_log_gap :
    Tendsto (fun n : ℕ ↦ (n.primeCounting * log n - Chebyshev.theta n) / n) atTop (𝓝 0) := by
  have h := Chebyshev.integral_theta_div_log_sq_isLittleO
  have ht := h.tendsto_div_nhds_zero
  refine (ht.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log n := log_pos (by linarith)
  have hp := Chebyshev.primeCounting_eq_theta_div_log_add_integral hn'
  rw [Nat.floor_natCast] at hp
  simp only [Function.comp_apply]
  rw [eq_sub_of_add_eq' hp.symm]
  field_simp

private theorem classCount_log_gap (q a n : ℕ) :
    classCount q a n * log n - thetaAP q a n ∈
      Set.Icc 0 (n.primeCounting * log n - Chebyshev.theta n) := by
  let s := (range n).filter fun p ↦ p.Prime ∧ p % q = a
  have hsub : s ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hp₁, hp₂, _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hp₁).le, hp₂⟩
  have hnonneg (p : ℕ) (hp : p ∈ n.primesLE) : 0 ≤ log n - log p := by
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hle))
  have hsum (t : Finset ℕ) : ∑ p ∈ t, (log n - log p) =
      t.card * log n - ∑ p ∈ t, log p := by simp [sum_sub_distrib]
  change s.card * log n - ∑ p ∈ s, log p ∈ _
  rw [← hsum, Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting, ← hsum]
  exact ⟨sum_nonneg fun p hp ↦ hnonneg p (hsub hp),
    sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnonneg p hp⟩

/-- Prime counts in a reduced class, normalized by the strict cutoff divided by its logarithm. -/
theorem tendsto_classCount_mul_log_div {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    Tendsto (fun n : ℕ ↦ classCount q a n * log n / n) atTop (𝓝 (1 / q.totient : ℝ)) := by
  have hgap : Tendsto (fun n : ℕ ↦ (classCount q a n * log n - thetaAP q a n) / n)
      atTop (𝓝 0) := squeeze_zero
    (fun n ↦ div_nonneg (classCount_log_gap q a n).1 n.cast_nonneg)
    (fun n ↦ div_le_div_of_nonneg_right (classCount_log_gap q a n).2 n.cast_nonneg)
    tendsto_primeCounting_log_gap
  simpa only [zero_add] using (hgap.add (tendsto_thetaAP_div hq ha hlt)).congr
    (fun n ↦ by ring)

private theorem classCount_four_oddPrime {a : ℕ} (ha : a = 1 ∨ a = 3) (m : ℕ) :
    (classCount 4 a (oddPrime m) : ℝ) =
      ∑ k ∈ range m, if oddPrime k % 4 = a then (1 : ℝ) else 0 := by
  calc
    _ = ∑ _p ∈ (range (oddPrime m)).filter (fun p ↦ p.Prime ∧ p % 4 = a), (1 : ℝ) := by
      simp [classCount]
    _ = _ := by
      rw [← filter_filter, sum_filter, sum_range_oddPrime]
      rcases ha with rfl | rfl <;> simp

/-- The first N odd primes have a limiting proportion of one half in the class 3 modulo 4. -/
theorem tendsto_rokickiDigit_mean :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (Real.rokickiDigit k : ℝ)) / n) atTop (𝓝 (1 / 2)) := by
  have hAP (a : ℕ) (ha : a = 1 ∨ a = 3) :
      Tendsto (fun n ↦ classCount 4 a (oddPrime n) * log (oddPrime n) / oddPrime n)
        atTop (𝓝 (1 / 2 : ℝ)) := by
    rcases ha with rfl | rfl <;>
      exact (tendsto_classCount_mul_log_div (q := 4) (by decide) (by decide) (by decide)).comp
        oddPrime_strictMono.tendsto_atTop
  have h₁ := hAP 1 (Or.inl rfl)
  have h₃ := hAP 3 (Or.inr rfl)
  have htot (n : ℕ) :
      (classCount 4 1 (oddPrime n) : ℝ) + classCount 4 3 (oddPrime n) = n := by
    rw [classCount_four_oddPrime (Or.inl rfl), classCount_four_oddPrime (Or.inr rfl),
      ← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range n, (1 : ℝ) := by
        apply sum_congr rfl
        intro k _
        rcases oddPrime_mod_four k with hk | hk <;> simp [hk]
      _ = _ := by simp
  have hd (n : ℕ) : (classCount 4 3 (oddPrime n) : ℝ) =
      ∑ k ∈ range n, (Real.rokickiDigit k : ℝ) := by
    rw [classCount_four_oddPrime (Or.inr rfl)]
    apply sum_congr rfl
    intro k _
    rcases oddPrime_mod_four k with hk | hk
    · simp [hk, Real.rokickiDigit_eq_zero_iff.mpr hk]
    · simp [hk, Real.rokickiDigit_eq_one_iff.mpr hk]
  have h := h₃.div (h₁.add h₃) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (oddPrime n : ℝ) := by exact_mod_cast oddPrime_pos n
  have hl := log_pos (show 1 < (oddPrime n : ℝ) by exact_mod_cast (prime_oddPrime n).one_lt)
  simp only [Pi.div_apply]
  rw [← add_div, ← add_mul, htot, ← hd]
  field_simp

end RokickiConstant.PNT
