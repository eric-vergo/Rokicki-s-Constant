/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapTrimCriterionTargets
import research.GapRankStride
import Mathlib.Algebra.Order.Chebyshev

/-! # The critical moment suffices on high-mass subsets -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

noncomputable def retainedSquares (N h : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ w ∈ I.image (taggedWord N 2 h),
    ((I.filter fun i ↦ taggedWord N 2 h i = w).card:ℝ)^2

private theorem retained_mass {N h : ℕ} {I D : Finset ℕ} (hi : I ⊆ D) :
    (I.card:ℝ)^2 ≤ (I.image (taggedWord N 2 h)).card * retainedSquares N h D := by
  let Y := taggedWord N 2 h
  let n w := ((D.filter fun i ↦ Y i = w).card:ℝ)
  have ht : (I.card:ℝ) ≤ ∑ w ∈ I.image Y, n w := by
    have he : ∑ w ∈ I.image Y, ((I.filter fun i ↦ Y i = w).card:ℝ) = I.card := by
      rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun i hx ↦ mem_image_of_mem Y hx)]
    exact he.ge.trans (sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi)))
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans
    ((sq_sum_le_card_mul_sum_sq (s := I.image Y) (f := n)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (image_mono Y hi)
        (fun _ _ _ ↦ sq_nonneg _)) (by positivity)))

private theorem retained_bound {N h A : ℕ} {I D : Finset ℕ} {c ε : ℝ} (he : 0 < ε)
    (hc : 0 < c) (hx : 0 < log N)
    (ha : (A:ℝ) ≤ ((h:ℝ)+1)*(log N/2-1))
    (hi : I ⊆ D)
    (hs : (I.image (taggedWord N 2 h)).card ≤ rankPeriod N * (A+h+1).choose (h+1))
    (hr : (exp 1/(2*c))^(h+1) ≤ ε^2)
    (ht : (c*log N)^(h+1)*rankPeriod N*retainedSquares N h D ≤ (N:ℝ)^2) :
    (I.card:ℝ) ≤ ε*N := by
  have hh := strides_support (A := A) (t := 1) (k := h+1) (x := log N)
    (by omega) (by positivity : 0 < exp 1/2) (by rw [show 2*(exp 1/2)/exp 1 = 1 by field_simp]; simp) (by simpa using ha)
  rw [Nat.cast_one,one_mul] at hh
  rw [add_assoc A h 1] at hs
  have hw := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_mul] at hw
  have hp : 0 ≤ retainedSquares N h D := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu := (retained_mass hi).trans (mul_le_mul_of_nonneg_right
    (hw.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) hp)
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ?_
  rw [mul_pow ε]
  refine le_trans (le_of_eq ?_) (mul_le_mul hr ht (by positivity) (sq_nonneg _))
  rw [show exp 1/2*log N = (exp 1/(2*c))*(c*log N) by field_simp,mul_pow]
  ring

theorem trimmedStrideCriterion_proof : trimmedStrideCriterion := by
  intro hb
  apply shortRankCriterion_proof
  intro ε he
  obtain ⟨c,hc,h⟩ := hb (ε/4) (by positivity)
  have hc' : 0 < c := (by positivity : 0 < exp 1/2).trans hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ exp 1/(2*c)) ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨k,hk,hr⟩ := (h.and_eventually
    ((ht.comp (tendsto_add_atTop_nat 1)).eventually_le_const
      (by positivity : 0 < (ε/4)^2))).exists
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by positivity : 0 < ε/2)
  refine (hk.and_eventually ((eventually_gt_atTop (2*k+1)).and ((hl.eventually_ge_atTop 2).and
    ((hl.eventually_ge_atTop (2/ε)).and (hn.eventually_ge_atTop (2*(k:ℝ))))))).mono ?_
  rintro N ⟨hm,hn',hx,he',hd⟩ f hf
  change 2 ≤ log N at hx
  obtain ⟨D,hD,hδ,ht'⟩ := hm
  let A := ⌊((k:ℝ)+1)*(log N/2-1)⌋₊
  have ha : (A:ℝ) ≤ ((k:ℝ)+1)*(log N/2-1) :=
    Nat.floor_le (mul_nonneg (by positivity) (by linarith))
  obtain ⟨I,hi,_,hcost,hs⟩ := taggedWordLaw_proof N 2 k A (by omega)
  have hsize : ((I ∩ D).image (taggedWord N 2 k)).card ≤
      rankPeriod N * (A+k+1).choose (k+1) :=
    (card_le_card (image_mono _ inter_subset_left)).trans hs
  have hv := retained_bound (by positivity : 0 < ε/4) hc' (by linarith : 0 < log N)
    ha inter_subset_right hsize hr ht'
  have htotal : (I ∪ D).card ≤ N := by
    have : D ⊆ Ico N (2*N) := hD.trans (Ico_subset_Ico le_rfl (Nat.sub_le _ _))
    exact (card_le_card (union_subset hi this)).trans (by rw [Nat.card_Ico]; omega)
  have hc' : (I.card:ℝ)+D.card ≤ (N:ℝ)+(I ∩ D).card := by
    exact_mod_cast (card_union_add_card_inter I D).symm.le.trans (Nat.add_le_add_right htotal _)
  have hI : (I.card:ℝ) ≤ ε/2*N := by linarith only [hv,hδ,hc']
  refine le_trans ?_ ((strides_cost (by omega : 1 < N) hd hI (Nat.lt_floor_add_one _).le hcost).trans
    (shortRankSum_le hf))
  have hp := (div_le_iff₀ he).mp (show 2/ε ≤ log N from he')
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) N)]

end RokickiConstant.GapCarry
