/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAllBases
import research.MahlerWeightTargets
import research.NativePrimeClassDensity

/-!
# Nonconstant weights on reduced residue classes modulo a prime divisor of the radix
-/

open PowerSeries Finset Filter Topology
open scoped RatFunc LaurentSeries

namespace RokickiConstant

variable {q : ℕ} [NeZero q]

private noncomputable def classIndicator (v : (ZMod q)ˣ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if coprimePrimeUnit q n = v then 1 else 0

private theorem classIndicator_mean (v : (ZMod q)ˣ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (classIndicator v i : ℝ)) / n)
      atTop (𝓝 (1 / q.totient)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := (PNT.tendsto_coprimePrimeUnit_class_mean v).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_range_succ']
  simp only [classIndicator, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_add, add_zero]
  field_simp

/-- Two distinct residue weights over a finite field suffice for infinite kernel rank.
Only the second chosen class is counted in the density argument. -/
theorem ShiuHypothesis.not_fg_nativeWeightSeries {K : Type} [Field K] [Finite K]
    (h : ShiuHypothesis q) (w : (ZMod q)ˣ → K) {u v : (ZMod q)ˣ} (huv : w u ≠ w v)
    {b : ℕ} (hb : 2 ≤ b) :
    ¬ (Submodule.span K (radixKernel b fun n ↦ coeff n (nativeWeightSeries w))).FG := by
  intro hfg
  let a (n : ℕ) := coeff n (nativeWeightSeries w)
  have hv (n : ℕ) : a (n + 1) = w (coprimePrimeUnit q n) := by
    simp [a, nativeWeightSeries]
  have htr : HasBlockTransport b a := hasBlockTransport_of_radixKernel_fg a
    (c := id) Function.injective_id hfg
  apply not_hasBlockTransport (z := w u) _ _ htr
  · intro L
    obtain ⟨k, hk⟩ := h.exists_run u L
    exact ⟨k + 1, fun i hi ↦ by rw [Nat.add_right_comm, hv, hk i hi]⟩
  · intro j hj
    have ht : 0 < (1 / q.totient : ℝ) := by
      exact one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
    filter_upwards [eventually_exists_ne_zero_of_tendsto_mean ht (classIndicator_mean v) hb hj]
      with m hm
    obtain ⟨r, hr, hn⟩ := hm
    refine ⟨r, hr, ?_⟩
    cases he : j * b ^ m + r with
    | zero => simp [he, classIndicator] at hn
    | succ n =>
      simp only [he, classIndicator, ne_eq, ite_eq_right_iff] at hn
      have hi : coprimePrimeUnit q n = v := by by_contra hx; simp_all
      rw [hv, hi]
      exact huv.symm

/-- An integer weight with two different residues modulo a prime dividing the radix
has an independent family of dilations over every characteristic-zero coefficient field. -/
theorem ShiuHypothesis.independentNativeWeightDilates_of_mod {p b : ℕ} [Fact p.Prime]
    (h : ShiuHypothesis q) (hb : 2 ≤ b) (hpb : p ∣ b)
    (w : (ZMod q)ˣ → ℤ) {u v : (ZMod q)ˣ} (huv : (w u : ZMod p) ≠ (w v : ZMod p))
    (K : Type*) [Field K] [CharZero K] :
    IndependentNativeWeightDilates K b (by omega) (fun x ↦ (w x : K)) := by
  let f : PowerSeries ℤ := X * PowerSeries.mk (w ∘ coprimePrimeUnit q)
  let V (i : Option ℕ) := i.elim 1 fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) f
  have hz := linearIndependent_dilates_zmod (F := nativeWeightSeries (fun x ↦ (w x : ZMod p)))
    hb hpb (h.not_fg_nativeWeightSeries _ huv hb)
  have hred : LinearIndependent (RatFunc (ZMod p)) fun i ↦
      ((map (Int.castRingHom (ZMod p)) (V i) : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) := by
    convert hz using 1
    funext i
    cases i with
    | none => simp [V]
    | some j =>
      simp only [V, Option.elim_some, map_expand, f, map_mul, map_X, nativeWeightSeries]
      congr 3
  have hh := linearIndependent_ratFunc_of_zmod p K V hred
  unfold IndependentNativeWeightDilates
  convert hh using 1
  funext i
  cases i with
  | none => simp [V]
  | some j =>
    simp only [V, Option.elim_some, map_expand, f, map_mul, map_X, nativeWeightSeries]
    congr 3

end RokickiConstant
