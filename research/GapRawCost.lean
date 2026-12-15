/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRawStrideTargets
import research.GapRankStride
import Mathlib.Algebra.Order.Chebyshev

/-! # Fixed phase cost and untagged second moments -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries ErdosTailOrbit

theorem fixed_phase_rank (hq : ¬Irrational primeSeries) :
    ∃ t : ℕ, 0 < t ∧ pastRankGapAt (fun _ ↦ t) := by
  obtain ⟨t,ht,hp⟩ := rational_phase hq
  refine ⟨t,ht,pastRankGapAt_of_label ?_⟩
  intro _
  obtain ⟨a,ha⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop (2*a+2)] with N hn L hL i hi j hj he hf
  have hu : i ≡ j [MOD t] := he
  have hv := ha a le_rfl i (by omega) j (by omega) he
  have hw : ⌊gapTail i⌋₊ = ⌊gapTail j⌋₊ := by omega
  have hs (k : ℕ) : ⌊gapTail (i-L+k)⌋₊%2 = ⌊gapTail (j-L+k)⌋₊%2 :=
    ha a le_rfl _ (by omega) _ (by omega)
      ((hu.sub (by omega : L ≤ i) (by omega : L ≤ j) Nat.ModEq.rfl).add_right k)
  have hh := label_congr (by omega : 1 ≤ i-L) (by omega : 1 ≤ j-L) hs L
  rw [Nat.sub_add_cancel (by omega : L ≤ i),Nat.sub_add_cancel (by omega : L ≤ j),hw] at hh
  exact Nat.ModEq.add_right_cancel' _ hh

private theorem raw_mass {L h : ℕ} {I D : Finset ℕ} (hi : I ⊆ D) :
    (I.card:ℝ)^2 ≤ (I.image (signatureWord L 2 h)).card * rawSquares L 2 h D := by
  let Y := signatureWord L 2 h
  let n w := ((D.filter fun i ↦ Y i = w).card:ℝ)
  have ht : (I.card:ℝ) ≤ ∑ w ∈ I.image Y, n w := by
    have he : ∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ) = I.card := by
      rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun i hx ↦ mem_image_of_mem Y hx)]
    exact he.ge.trans (sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi)))
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans
    ((sq_sum_le_card_mul_sum_sq (s := I.image Y) (f := n)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (image_mono Y hi)
        (fun _ _ _ ↦ sq_nonneg _)) (by positivity)))

theorem raw_small_support {N L h A t : ℕ} {I D : Finset ℕ} {a c ε : ℝ}
    (he : 0 < ε) (hc : 0 < c)
    (ha : (A:ℝ) ≤ ((h:ℝ)+1)*(a*log N-1))
    (hi : I ⊆ D)
    (hs : (I.image (signatureWord L 2 h)).card ≤ t * (A+h+1).choose (h+1))
    (hr : t*(exp 1*a/c)^(h+1) ≤ ε^2)
    (ht : (c*log N)^(h+1)*rawSquares L 2 h D ≤ (N:ℝ)^2) :
    (I.card:ℝ) ≤ ε*N := by
  have hh := strides_support (A := A) (t := 1) (k := h+1) (x := 2*(a*log N))
    (by omega) (by positivity : 0 < exp 1/2)
    (by rw [show 2*(exp 1/2)/exp 1 = 1 by field_simp]; simp)
    (by simpa using ha)
  rw [Nat.cast_one,one_mul] at hh
  rw [add_assoc A h 1] at hs
  have hw := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_mul] at hw
  have hp : 0 ≤ rawSquares L 2 h D := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu := (raw_mass hi).trans (mul_le_mul_of_nonneg_right
    (hw.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) hp)
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ?_
  rw [mul_pow ε]
  refine le_trans (le_of_eq ?_) (mul_le_mul hr ht (by positivity) (sq_nonneg _))
  rw [show exp 1/2*(2*(a*log N)) = (exp 1*a/c)*(c*log N) by field_simp,mul_pow]
  ring

theorem raw_cost_false {N A h m R : ℕ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hn : 0 < (N:ℝ)) (hx : 1/δ ≤ log N)
    (hh : 2*(h:ℝ) ≤ δ*N) (hm : (m:ℝ) ≤ 2*δ*N)
    (ha : ((h:ℝ)+1)*((1/2-δ)*log N-1) ≤ (A:ℝ)+1)
    (hc : (N-2*h-m)*(A+1) ≤ (h+1)*R)
    (hr : (R:ℝ) ≤ (1/2-8*δ)*(N*log N)) : False := by
  let b := N-2*h-m
  have hb : (1-3*δ)*N ≤ b := by
    have ht : N ≤ b+2*h+m := by unfold b; omega
    have hv : (N:ℝ) ≤ b+2*(h:ℝ)+m := by exact_mod_cast ht
    linarith
  have h₀ := (div_le_iff₀ hd).mp hx
  have hp := (by positivity : 0 < 1/δ).trans_le hx
  have h₁ : (b:ℝ)*((A:ℝ)+1) ≤ ((h:ℝ)+1)*R := by exact_mod_cast hc
  have h₂ : (b:ℝ)*((1/2-δ)*log N-1) ≤ R := by
    apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)+1 by positivity)
    exact (mul_left_comm _ _ _).le.trans
      ((mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans h₁)
  have h₃ := mul_le_mul hb (show (1/2-2*δ)*log N ≤ (1/2-δ)*log N-1 by linarith)
    (mul_nonneg (by linarith) hp.le) (Nat.cast_nonneg _)
  have h₄ : 1/2-8*δ < (1-3*δ)*(1/2-2*δ) := by nlinarith
  have h₅ := mul_lt_mul_of_pos_right h₄ (mul_pos hn hp)
  linarith only [h₃,h₂,hr,h₅]

end RokickiConstant.GapCarry
