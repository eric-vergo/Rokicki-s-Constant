/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleEulerConvergence
import research.QuadraticGapHeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A sparse quantitative Hardy–Littlewood hypothesis for Erdős 251 -/

open Finset Filter Real
open scoped Topology
namespace RokickiConstant.QuadraticGapPatterns
open PrimeGapDensity PrimeTupleSelberg ErdosPrimeSeries

/-- Natural dyadic cutoff with logarithm m⁶ log 2. -/
def diagonalHeight (m : ℕ) : ℕ := 2 ^ (m^6)

/-- Prime translates whose integer starting point is in the half-open dyadic interval. -/
def dyadicTuples (T : Finset ℕ) (X : ℕ) := (Ico X (2*X)).filter
  fun n ↦ ∀ a ∈ T, (n+a).Prime

/-- Only base lower and admissible one-point upper estimates in the indicated
dyadic intervals are required. The main term uses the left endpoint logarithm. -/
def diagonalCounts (σ : Finset ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop,
    let X := diagonalHeight m
    let T := offsets m
    let main := fun A : Finset ℕ ↦ σ A * X / log X ^ A.card
    main T / 2 ≤ ((dyadicTuples T X).card : ℝ) ∧
    ∀ u ∈ unwanted m, Admissible (insert u T) →
      ((dyadicTuples (insert u T) X).card : ℝ) ≤ 2 * main (insert u T)

private theorem nonadmissible_empty {T : Finset ℕ} {X : ℕ} (hT : ¬ Admissible T)
    (hX : T.card < X) : dyadicTuples T X = ∅ := by
  unfold Admissible at hT
  push Not at hT
  obtain ⟨p,hp,hn⟩ := hT
  have hpT : p ≤ T.card := by
    let V := T.image (· % p)
    have hfull : range p ⊆ V := by
      intro r hr
      have hrp : r < p := mem_range.mp hr
      obtain ⟨a,ha,hdiv⟩ := hn (p-r)
      refine mem_image.mpr ⟨a,ha,?_⟩
      have he : p ∣ (p-r)+a := hdiv
      have hm : a ≡ r [MOD p] := by
        apply Nat.ModEq.add_left_cancel' (c := p-r)
        rw [show p-r+r=p by omega]
        simpa [Nat.modEq_iff_dvd, Nat.modEq_zero_iff_dvd] using
          ((Nat.modEq_zero_iff_dvd.mpr he).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm)
      exact Eq.trans hm (Nat.mod_eq_of_lt hrp)
    exact (by simpa using card_le_card hfull : p ≤ V.card).trans card_image_le
  apply eq_empty_iff_forall_notMem.mpr
  intro n h
  obtain ⟨hnX,ht⟩ := mem_filter.mp h
  obtain ⟨a,ha,hdiv⟩ := hn n
  have he := (Nat.prime_dvd_prime_iff_eq hp (ht a ha)).mp hdiv
  have hnx := (mem_Ico.mp hnX).1
  omega

private theorem offset_card (m : ℕ) : (offsets m).card = m+1 := by
  rw [offsets, card_image_of_injective _ (by
    intro a b hab
    dsimp at hab
    rcases lt_trichotomy a b with h|h|h
    · have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    · exact h
    · have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega), card_range]

private theorem base_cleanup {m X : ℕ} (hbad : ∀ q ∈ dyadicTuples (offsets m) X,
    ¬ cleanPattern (offsets m) (unwanted m) q) :
    (dyadicTuples (offsets m) X).card ≤ ∑ u ∈ unwanted m, (dyadicTuples (insert u (offsets m)) X).card := by
  classical
  apply (card_le_card (t := (unwanted m).biUnion (fun u ↦ dyadicTuples (insert u (offsets m)) X)) _).trans
    card_biUnion_le
  intro q hq
  have H := hbad q hq
  obtain ⟨hqX,ht⟩ := mem_filter.mp hq
  have h : ¬ ∀ u ∈ unwanted m, ¬(q+u).Prime := fun h ↦ H ⟨ht,h⟩
  push Not at h
  obtain ⟨u,hu,hp⟩ := h
  exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hqX,by simpa using And.intro hp ht⟩⟩

/-- The exp(m⁶ log 2) cutoff permits quadratic-length composite masks
using only one-point extension upper bounds. -/
theorem moderateCleanHeights_of_diagonal {σ : Finset ℕ → ℝ}
    (hlim : ∀ T, Tendsto (singularPartial T) atTop (𝓝 (σ T)))
    (hpos : ∀ T, Admissible T → 0 < σ T) (hdiag : diagonalCounts σ) :
    moderateCleanHeights 4 6 := by
  intro k
  obtain ⟨m, hmcount, hmk, hm⟩ := (hdiag.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop 100))).exists
  let T := offsets m
  let U := unwanted m
  let X := diagonalHeight m
  let H := 2*m^2+8*m+12
  let L := log (X:ℝ)
  have hmR : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hx : 0<X := by dsimp [X,diagonalHeight]; positivity
  have hlog : L = (m:ℝ)^6 * log 2 := by simp [L,X,diagonalHeight, Real.log_pow]
  have hL : 0<L := by rw [hlog]; positivity
  have hH : (H:ℝ)+1 ≤ 23*(m:ℝ)^2 := by dsimp [H]; push_cast; nlinarith
  have hfast : 4*((H:ℝ)+1)^2 < L := by
    rw [hlog]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (H:ℝ)+1) hH 2
    have hlarge : (5000:ℝ) < (m:ℝ)^2 := by nlinarith
    have hpow : (5000:ℝ)*m^4 < (m:ℝ)^2*m^4 := by gcongr
    have hlog2 := Real.log_two_gt_d9
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ m^6) (show 0 ≤ log 2 - 1/2 by linarith)]
  have hsmall : m+2 < X := by
    dsimp [X,diagonalHeight]
    have hpow := Nat.lt_two_pow_self (n := m^6)
    have hm6 : m+2 ≤ m^6 := by nlinarith [Nat.pow_le_pow_right hm1 (by decide : 2 ≤ 6)]
    omega
  have hT (a) (ha : a ∈ T) : a ≤ H := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have h := Nat.pow_le_pow_left (show j ≤ m by have := mem_range.mp hj; omega) 2
    dsimp [H]; omega
  have hU (u) (hu : u ∈ U) : u ≤ H := by have := mem_range.mp (mem_sdiff.mp hu).1; dsimp [H]; omega
  have hnot (u) (hu : u ∈ U) : u ∉ T := (mem_sdiff.mp hu).2
  have hcard : U.card ≤ H+1 := by
    apply (card_le_card (t := range (H+1)) _).trans_eq (card_range _)
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (hU u hu))
  let base := σ T * X / L^T.card
  have hbase : 0 < base := div_pos (mul_pos (hpos T (admissible_offsets m))
    (by exact_mod_cast hx)) (pow_pos hL _)
  have bound (u) (hu : u ∈ U) :
      ((dyadicTuples (insert u T) X).card : ℝ) ≤ 2 * base * (H+1) / L := by
    by_cases hadm : Admissible (insert u T)
    · apply (hmcount.2 u hu hadm).trans
      have hh := singularLimit_insert_le (hnot u hu) (hU u hu) hT (hlim T) (hlim (insert u T))
      change 2*(σ (insert u T)*X/L^(insert u T).card) ≤ _
      rw [card_insert_of_notMem (hnot u hu), pow_succ]
      calc
        _ ≤ 2*((σ T*(H+1))*X/(L^T.card*L)) := by gcongr
        _ = _ := by dsimp [base]; ring
    · rw [nonadmissible_empty hadm (by simpa [T, card_insert_of_notMem (hnot u hu), offset_card] using hsmall)]
      simp only [card_empty, Nat.cast_zero]
      positivity
  obtain ⟨q,hq,hclean⟩ : ∃ q ∈ dyadicTuples T X, cleanPattern T U q := by
    by_contra! h
    have hct : (dyadicTuples T X).card ≤ ∑ u ∈ U, (dyadicTuples (insert u T) X).card := base_cleanup h
    have hct' : ((dyadicTuples T X).card : ℝ) ≤ ∑ u ∈ U, ((dyadicTuples (insert u T) X).card : ℝ) := by exact_mod_cast hct
    have htot := hct'.trans (sum_le_sum bound)
    rw [sum_const,nsmul_eq_mul] at htot
    have hab : base/2 ≤ ((dyadicTuples T X).card : ℝ) := hmcount.1
    have hcard' : (U.card : ℝ) ≤ H+1 := by exact_mod_cast hcard
    have hr := (hab.trans htot).trans (mul_le_mul_of_nonneg_right hcard' (by positivity))
    have hfalse : (H+1:ℝ) * (2*base*(H+1)/L) < base/2 := by
      rw [← mul_div_assoc, div_lt_iff₀ hL]
      nlinarith [mul_lt_mul_of_pos_right hfast hbase]
    linarith
  obtain ⟨hqX,hqT⟩ := mem_filter.mp hq
  have hqP : q.Prime := by
    have h₀ : 0 ∈ T := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    simpa using hqT 0 h₀
  refine ⟨m,hmk,q,hqP,hclean,?_⟩
  have hq2 := (mem_Ico.mp hqX).2
  have hm2 : m^2 ≤ X := by
    apply le_trans _ (Nat.lt_two_pow_self (n := m^6)).le
    exact Nat.pow_le_pow_right hm1 (by decide)
  have hheight : ((q+2*m^2 : ℕ) : ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast (show q+2*m^2 ≤ 4*X by omega)
  have Hlog := log_le_log (by exact_mod_cast (show 0 < q+2*m^2 by have := hqP.pos; omega)) hheight
  rw [log_mul (by norm_num) (by exact_mod_cast hx.ne' : (X:ℝ) ≠ 0)] at Hlog
  change _ ≤ 4*(m:ℝ)^6
  have hlg1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hlg4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hhX : log (X:ℝ) ≤ (m:ℝ)^6 := by
    change L ≤ _
    rw [hlog]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h6 : (2:ℝ) ≤ m^6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hmR 6]
  linarith

/-- The sole prime-counting premise is the dyadic estimate for the quadratic
base and its admissible one-point extensions at the specified sparse heights. -/
theorem moderateCleanHeights_of_diagonalCounts (h : diagonalCounts singularSeries) :
    moderateCleanHeights 4 6 :=
  moderateCleanHeights_of_diagonal tendsto_singularPartial (fun T ↦ (singularSeries_pos_iff T).2) h

/-- A Cramér-type upper bound and the sparse diagonal prime-tuple count
together imply irrationality of the actual Erdős prime series. -/
theorem irrational_of_cramer_of_diagonalCounts {C : ℝ} (hC : 0 ≤ C)
    (hg : cramerGapBound C) (h : diagonalCounts singularSeries) :
    Irrational ErdosPrimeSeries.primeSeries :=
  irrational_of_cramer_of_moderateCleanHeights hC hg (moderateCleanHeights_of_diagonalCounts h)

end RokickiConstant.QuadraticGapPatterns
#print axioms RokickiConstant.QuadraticGapPatterns.moderateCleanHeights_of_diagonal

#print axioms RokickiConstant.QuadraticGapPatterns.irrational_of_cramer_of_diagonalCounts
