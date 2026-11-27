/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleCleanup
import Mathlib.FieldTheory.Finite.Basic

/-! # Fixed quadratic prime patterns and their terminal tail

The quadratic offsets and the empty exit interval are those used in Johan
Land's conditional argument for Erdős problem 251. -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.QuadraticGapPatterns
open PrimeGapDensity PrimeTupleSelberg ErdosTailOrbit ErdosPrimeSeries PNT

/-- Required offsets through the m-th successor. -/
def offsets (m : ℕ) := (range (m+1)).image fun j ↦ 2*j^2

/-- All remaining offsets inside the block and the empty exit interval. -/
def unwanted (m : ℕ) := range (2*m^2 + 8*m + 13) \ offsets m

/-- At an odd prime, use a nonsquare to avoid all the required offsets. -/
theorem admissible_offsets (m : ℕ) : Admissible (offsets m) := by
  intro p hp
  by_cases h₂ : p = 2
  · subst p
    refine ⟨1, ?_⟩
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using h₂)
  refine ⟨(-2*u).val, ?_⟩
  intro a ha hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have H := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at H
  rw [ZMod.natCast_zmod_val] at H
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun h ↦ h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa [← ZMod.natCast_eq_zero_iff] using hn
  apply hu
  refine ⟨j, ?_⟩
  apply mul_left_cancel₀ htwo
  linear_combination -H

/-- Any fixed main term for the quadratic primes survives imposing every
compositeness condition in the required closed interval. -/
theorem clean_quadratic_mainTerm (m : ℕ) (c : ℝ)
    (h : Tendsto (fun X : ℕ ↦ (primeCount (fun n ↦ ∀ a ∈ offsets m, (n+a).Prime) X : ℝ) *
      log X ^ (offsets m).card / X) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ ↦ (primeCount (cleanPattern (offsets m) (unwanted m)) X : ℝ) *
      log X ^ (offsets m).card / X) atTop (𝓝 c) :=
  tendsto_cleanPattern_of_mainTerm _ _ (Finset.disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 ha) _ h

/-- The selected primes are consecutive. The next prime after the block
is strictly beyond the exit interval. -/
theorem clean_geometry {q m : ℕ} (hq : q.Prime)
    (h : cleanPattern (offsets m) (unwanted m) q) :
    let n := Nat.count Nat.Prime q
    (∀ j ≤ m, Nat.nth Nat.Prime (n+j) = q+2*j^2) ∧
      q+2*m^2+8*m+12 < Nat.nth Nat.Prime (n+m+1) := by
  let n := Nat.count Nat.Prime q
  have hprime (j) (hj : j ≤ m) : (q+2*j^2).Prime :=
    h.1 _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  have repr (v : ℕ) (hp : v.Prime) (hv : q ≤ v) (hm : v ≤ q+2*m^2+8*m+12) :
      ∃ j ≤ m, v = q+2*j^2 := by
    let a := v-q
    have he : q+a=v := Nat.add_sub_of_le hv
    have ha : a ∈ offsets m := by
      by_contra hn
      exact (h.2 a (mem_sdiff.mpr ⟨mem_range.mpr (by dsimp [a]; omega),hn⟩)) (he ▸ hp)
    obtain ⟨j,hj,heq⟩ := mem_image.mp ha
    exact ⟨j,by have := mem_range.mp hj; omega,by rw [heq,he]⟩
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pat (j) (hj : j ≤ m) : Nat.nth Nat.Prime (n+j) = q+2*j^2 := by
    induction j with
    | zero => simp [n, Nat.nth_count hq]
    | succ j ih =>
      have ih := ih (by omega)
      let v := Nat.nth Nat.Prime (n+j+1)
      have hv : q+2*j^2 < v := ih ▸ inc (by omega : n+j<n+j+1)
      have hle : v ≤ q+2*(j+1)^2 := by
        by_contra! hn
        have H := Nat.le_nth_of_lt_nth_succ hn (hprime (j+1) hj)
        rw [ih] at H
        nlinarith
      obtain ⟨i,hi,hv'⟩ := repr v (Nat.prime_nth_prime _) (by omega)
        (hle.trans (by nlinarith [Nat.pow_le_pow_left hj 2]))
      have hl : j < i := by
        by_contra! h'
        have := Nat.pow_le_pow_left h' 2
        omega
      have hpow := Nat.pow_le_pow_left (show j+1 ≤ i by omega) 2
      change v = _
      omega
  refine ⟨pat, ?_⟩
  change q+2*m^2+8*m+12 < Nat.nth Nat.Prime (n+m+1)
  by_contra! hn
  have hp := pat m le_rfl
  have hh : Nat.nth Nat.Prime (n+m) < Nat.nth Nat.Prime (n+m+1) := inc (by omega)
  rw [hp] at hh
  obtain ⟨i,hi,he⟩ := repr (Nat.nth Nat.Prime (n+m+1)) (Nat.prime_nth_prime _) (by omega) hn
  have := Nat.pow_le_pow_left hi 2
  omega

/-- Exact propagation of the terminal error through a clean prefix. -/
theorem defect {q m : ℕ} (hq : q.Prime) (h : cleanPattern (offsets m) (unwanted m) q) :
    let n := Nat.count Nat.Prime q
    (2 : ℝ)^m * (gapTail n - 6) = gapTail (n+m) - (4*m+6) := by
  let n := Nat.count Nat.Prime q
  have hp := (clean_geometry hq h).1
  have step (j) (hj : j ≤ m) : (2:ℝ)^j * (gapTail n - 6) = gapTail (n+j) - (4*j+6) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have H := gapTail_succ (n+j)
      rw [show n+j+1=n+(j+1) by omega, hp j (by omega), hp (j+1) hj] at H
      push_cast at H
      rw [pow_succ, mul_right_comm, ih (by omega)]
      push_cast
      change _ = gapTail (n+(j+1)) - _
      linarith
  exact step m le_rfl

/-- The exit interval and nonnegativity of the rest of the infinite tail fix
the sign, independently of the size of the starting prime. -/
theorem positive_excess {q m : ℕ} (hq : q.Prime) (h : cleanPattern (offsets m) (unwanted m) q) :
    6 < gapTail (Nat.count Nat.Prime q) := by
  let n := Nat.count Nat.Prime q
  have hp := clean_geometry hq h
  have ht := gapTail_succ (n+m)
  have hnext : (q:ℝ) + 2*(m:ℝ)^2 + 8*m+12 < Nat.nth Nat.Prime (n+m+1) := by
    exact_mod_cast hp.2
  rw [hp.1 m le_rfl] at ht
  push_cast at ht
  have hnn : 0 ≤ gapTail (n+m+1) := tsum_nonneg fun j ↦ by positivity
  have hdef := defect hq h
  change (2:ℝ)^m * (gapTail n - 6) = gapTail (n+m) - (4*m+6) at hdef
  have H : 0 < (2:ℝ)^m * (gapTail n - 6) := by linarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : (0:ℝ)<2^m)).mp H)

/-- For fixed m, bounded terminal tails form a zero proportion of clean
quadratic blocks, assuming only a positive lower main term for the base tuple. -/
theorem terminal_fraction_zero (m : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ᶠ X : ℕ in atTop, c ≤
      (primeCount (fun n ↦ ∀ a ∈ offsets m, (n+a).Prime) X : ℝ) * log X^(offsets m).card/X) :
    let A := cleanPattern (offsets m) (unwanted m)
    Tendsto (fun X : ℕ ↦ (primeCount (fun q ↦ A q ∧ gapTail (Nat.count Nat.Prime q + m) ≤ K) X : ℝ) /
      primeCount A X) atTop (𝓝 0) := by
  let A := cleanPattern (offsets m) (unwanted m)
  let B := 6 + (K - (4*m+6)) / (2:ℝ)^m
  have hd : Disjoint (offsets m) (unwanted m) := Finset.disjoint_left.mpr fun _ ha hb ↦
    (mem_sdiff.mp hb).2 ha
  have hlo : ∀ᶠ X : ℕ in atTop, c/2 ≤ (primeCount A X : ℝ) * log X ^ (offsets m).card/X := by
    filter_upwards [hbase, (tendsto_cleanPattern_loss _ _ hd).eventually_lt_const
      (show 0 < c/2 by positivity)] with X hx he
    simp only [sub_mul,sub_div] at he
    dsimp [A]
    linarith
  have hct (X : ℕ) : primeCount (fun q ↦ A q ∧ gapTail (Nat.count Nat.Prime q + m) ≤ K) X ≤
      primeCount (fun q ↦ A q ∧ boundedStarts B q) X := by
    apply (primeCount_le_add (E := ∅) _ X).trans_eq (Nat.add_zero _)
    intro q hq _ h
    refine ⟨h.1, Nat.count Nat.Prime q, Nat.nth_count hq, ?_⟩
    have H := defect hq h.1
    dsimp only at H
    change gapTail _ ≤ 6 + _ / _
    apply (le_add_of_sub_left_le _)
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
    linarith [h.2]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Eventually.of_forall fun X ↦ div_le_div_of_nonneg_right (by exact_mod_cast hct X)
      (Nat.cast_nonneg _))
    (tendsto_bounded_fraction_of_lower A _ (by positivity : 0<c/2) hlo B)

/-- A joint terminal bound on an unbounded sequence of clean lengths suffices.
The envelope is allowed to grow with m provided its discounted value tends to zero. -/
theorem irrational_of_terminal_envelope (H : ℕ → ℝ)
    (hH : Tendsto (fun m ↦ H m / (2:ℝ)^m) atTop (𝓝 0))
    (occ : ∀ k : ℕ, ∃ m ≥ k, ∃ q : ℕ, q.Prime ∧ cleanPattern (offsets m) (unwanted m) q ∧
      gapTail (Nat.count Nat.Prime q + m) ≤ H m) : Irrational primeSeries := by
  apply irrational_primeSeries_of_gapTail_six
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hH.eventually_lt_const hε)
  obtain ⟨m,hm,q,hq,hclean,hterm⟩ := occ k
  refine ⟨Nat.count Nat.Prime q, positive_excess hq hclean, ?_⟩
  have H₁ := defect hq hclean
  have H₂ := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^m)).mp (hk m hm)
  have H₃ : (2:ℝ)^m * (gapTail (Nat.count Nat.Prime q) - 6) < 2^m * ε := by
    dsimp only at H₁
    linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [(mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<2^m)).mp H₃]

/-- A polynomial bound in the matched length is one sufficient terminal envelope. -/
theorem irrational_of_polynomial_terminal (C : ℝ) (a : ℕ)
    (occ : ∀ k : ℕ, ∃ m ≥ k, ∃ q : ℕ, q.Prime ∧ cleanPattern (offsets m) (unwanted m) q ∧
      gapTail (Nat.count Nat.Prime q + m) ≤ C * m^a) : Irrational primeSeries := by
  apply irrational_of_terminal_envelope (fun m ↦ C * m^a) _ occ
  simpa [mul_div_assoc] using
    (tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)).const_mul C

set_option maxRecDepth 10000 in
/-- At 1319 the required primes are 1319, 1321 and 1327. The next prime,
1361, lies beyond the exit cutoff 1355. -/
theorem fixture_1319 : Nat.Prime 1319 ∧ cleanPattern (offsets 2) (unwanted 2) 1319 := by
  unfold cleanPattern offsets unwanted
  decide +kernel

end RokickiConstant.QuadraticGapPatterns

#print axioms RokickiConstant.QuadraticGapPatterns.irrational_of_polynomial_terminal
#print axioms RokickiConstant.QuadraticGapPatterns.clean_quadratic_mainTerm

#print axioms RokickiConstant.QuadraticGapPatterns.terminal_fraction_zero
