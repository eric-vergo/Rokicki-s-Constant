/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuadraticGapPatterns
import Mathlib.NumberTheory.Bertrand

/-! # A conditional first-occurrence height test for Erdős 251 -/

open Filter Real
open scoped Topology
namespace RokickiConstant.QuadraticGapPatterns
open ErdosTailOrbit ErdosPrimeSeries PrimeTupleSelberg

/-- A global Cramér-type bound for actual successive prime gaps. -/
def cramerGapBound (C : ℝ) : Prop := ∀ i : ℕ,
    ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ) ≤
      C * (1 + log (Nat.nth Nat.Prime i)) ^ 2

private theorem log_nth_shift_le (i j : ℕ) : log (Nat.nth Nat.Prime (i+j)) ≤
    log (Nat.nth Nat.Prime i) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let k := i+j
    let p := Nat.nth Nat.Prime k
    have hp : p.Prime := Nat.prime_nth_prime _
    obtain ⟨q, hq, hpq, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hh : Nat.nth Nat.Prime (k+1) ≤ q := by
      by_contra! h
      exact (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ h hq)) hpq
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hnext : (0 : ℝ) < Nat.nth Nat.Prime (k+1) := by exact_mod_cast (Nat.prime_nth_prime _).pos
    have H := log_le_log hnext (by exact_mod_cast hh.trans h₂ :
      (Nat.nth Nat.Prime (k+1) : ℝ) ≤ 2*p)
    rw [log_mul (by norm_num) hpR.ne'] at H
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change log (Nat.nth Nat.Prime (k+1)) ≤ _
    change log (p:ℝ) ≤ log (Nat.nth Nat.Prime i) + j at ih
    push_cast
    linarith

/-- A pointwise log-squared prime-gap bound gives the same exponent for
the genuine discounted gap tail, with explicit factor six. -/
theorem gapTail_le_log_sq {C : ℝ} (hC : 0 ≤ C) (hg : cramerGapBound C) (i : ℕ) :
    gapTail i ≤ 6 * C * (1 + log (Nat.nth Nat.Prime i)) ^ 2 := by
  let L := 1 + log (Nat.nth Nat.Prime i)
  have hL : 1 ≤ L := by
    have hp := (Nat.prime_nth_prime i).pos
    exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hp))
  have hpos (j : ℕ) : 0 ≤ 1 + log (Nat.nth Nat.Prime (i+j)) := by
    have hp := (Nat.prime_nth_prime (i+j)).pos
    linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ Nat.nth Nat.Prime (i+j))]
  have hgt (j : ℕ) : 1 + log (Nat.nth Nat.Prime (i+j)) ≤ L * (j+1) := by
    have H := log_nth_shift_le i j
    change _ ≤ 1 + log (Nat.nth Nat.Prime i) at hL
    dsimp [L]
    nlinarith [mul_nonneg (show 0 ≤ log (Nat.nth Nat.Prime i) by linarith) (Nat.cast_nonneg (α := ℝ) j)]
  have hs : HasSum (fun j : ℕ ↦ ((j+1:ℕ):ℝ)^2 / 2^(j+1)) 6 := by
    have h₀ := hasSum_sq_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
    norm_num at h₀
    convert (hasSum_nat_add_iff' 1).mpr h₀ using 1
    · funext j
      simp [div_eq_mul_inv, inv_pow]
    · norm_num
  have hm := hs.mul_left (C*L^2)
  have hcomp (j) : ((Nat.nth Nat.Prime (i+j+1) - Nat.nth Nat.Prime (i+j) : ℕ) : ℝ) / 2^(j+1) ≤
      (C*L^2) * (((j+1:ℕ):ℝ)^2 / 2^(j+1)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (hg (i+j)).trans
    push_cast
    calc
      _ ≤ C*(L*(j+1))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos j) (hgt j) _) hC
      _ = _ := by ring
  have hsg := Summable.of_nonneg_of_le (fun j ↦ by positivity) hcomp hm.summable
  have H := hsg.tsum_le_tsum hcomp hm.summable
  rw [hm.tsum_eq] at H
  change gapTail i ≤ C * L^2 * 6 at H
  change _ ≤ 6*C*L^2
  linarith

/-- Joint quantitative hypothesis on clean-block height, separate from fixed
Hardy–Littlewood. At unbounded lengths the log of the terminal prime is at
most a fixed power of the block length. -/
def moderateCleanHeights (D : ℝ) (b : ℕ) : Prop :=
  ∀ k : ℕ, ∃ m ≥ k, ∃ q : ℕ, q.Prime ∧ cleanPattern (offsets m) (unwanted m) q ∧
    1 + log (q+2*m^2 : ℕ) ≤ D * m^b

theorem irrational_of_cramer_of_moderateCleanHeights {C D : ℝ} {b : ℕ} (hC : 0 ≤ C)
    (hg : cramerGapBound C) (hocc : moderateCleanHeights D b) : Irrational primeSeries := by
  apply irrational_of_polynomial_terminal (6*C*D^2) (b*2)
  intro k
  obtain ⟨m,hm,q,hq,hclean,hh⟩ := hocc k
  refine ⟨m,hm,q,hq,hclean,?_⟩
  have htail := gapTail_le_log_sq hC hg (Nat.count Nat.Prime q + m)
  rw [(clean_geometry hq hclean).1 m le_rfl] at htail
  apply htail.trans
  have hp : (1:ℝ) ≤ (q+2*m^2 : ℕ) := by exact_mod_cast (show 1 ≤ q+2*m^2 by have := hq.pos; omega)
  calc
    _ ≤ 6*C*(D*m^b)^2 := by gcongr
    _ = _ := by rw [pow_mul]; ring

/-- A positive exponential allowance on the logarithm of the matching prime
height still suffices: its square must grow more slowly than the binary discount. -/
theorem irrational_of_cramer_of_exponential_logHeight {C D a : ℝ} (hC : 0 ≤ C)
    (ha : a ^ 2 < 2) (hg : cramerGapBound C)
    (hocc : ∀ k : ℕ, ∃ m ≥ k, ∃ q : ℕ, q.Prime ∧ cleanPattern (offsets m) (unwanted m) q ∧
      1 + log (q+2*m^2 : ℕ) ≤ D*a^m) : Irrational primeSeries := by
  apply irrational_of_terminal_envelope (fun m ↦ (6*C*D^2) * (a^2)^m)
  · have hb : a^2/2 < 1 := by linarith
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ a^2/2) hb
    simpa [mul_div_assoc, div_pow] using hz.const_mul (6*C*D^2)
  · intro k
    obtain ⟨m,hm,q,hq,hclean,hh⟩ := hocc k
    refine ⟨m,hm,q,hq,hclean,?_⟩
    have ht := gapTail_le_log_sq hC hg (Nat.count Nat.Prime q + m)
    rw [(clean_geometry hq hclean).1 m le_rfl] at ht
    apply ht.trans
    have hp : (1:ℝ) ≤ (q+2*m^2 : ℕ) := by
      exact_mod_cast (show 1 ≤ q+2*m^2 by have := hq.pos; omega)
    calc
      _ ≤ 6*C*(D*a^m)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [log_nonneg hp]) hh _) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]; ring

end RokickiConstant.QuadraticGapPatterns
#print axioms RokickiConstant.QuadraticGapPatterns.irrational_of_cramer_of_moderateCleanHeights

#print axioms RokickiConstant.QuadraticGapPatterns.irrational_of_cramer_of_exponential_logHeight
