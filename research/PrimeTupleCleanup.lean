/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleUpperBound

/-! # Removing unwanted primes from a fixed translated pattern -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PrimeTupleSelberg
open PNT PrimeGapDensity

/-- Count every required prime shift and exclude every forbidden prime shift. -/
def cleanPattern (T U : Finset ℕ) (n : ℕ) : Prop :=
  (∀ a ∈ T, (n + a).Prime) ∧ ∀ u ∈ U, ¬ (n + u).Prime

/-- The difference of normalized fixed-pattern counts tends to zero, even
without assuming any lower bound for the original pattern. -/
theorem tendsto_cleanPattern_loss (T U : Finset ℕ) (hdis : Disjoint T U) :
    Tendsto (fun X : ℕ ↦ ((primeCount (fun n ↦ ∀ a ∈ T, (n + a).Prime) X : ℝ) -
      primeCount (cleanPattern T U) X) * log X ^ T.card / X) atTop (𝓝 0) := by
  classical
  let Q (u n : ℕ) := ∀ a ∈ insert u T, (n + a).Prime
  have hlim (u : U) : Tendsto
      (fun X : ℕ ↦ (primeCount (Q u) X : ℝ) * log X ^ T.card / X) atTop (𝓝 0) := by
    have hu : u.val ∉ T := fun h ↦ Finset.disjoint_left.mp hdis h u.property
    obtain ⟨C,hC⟩ := primeCount_tuple_log_bound (insert u.val T) (insert_nonempty ..)
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply squeeze_zero' (g := fun X : ℕ ↦ C / log X) (eventually_ge_atTop 2 |>.mono fun X hX ↦ by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) _)) X.cast_nonneg)
      _ (tendsto_const_nhds.div_atTop hlog)
    filter_upwards [hC, eventually_ge_atTop 2] with X hx hX
    have hp : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
    apply (le_div_iff₀ hp).mpr
    simp only [card_insert_of_notMem hu, pow_succ] at hx
    convert hx using 1; dsimp [Q]; ring
  let A := fun n ↦ ∀ a ∈ T, (n+a).Prime
  let C := cleanPattern T U
  have hcut (X : ℕ) : primeCount A X ≤ primeCount C X + ∑ u : U, primeCount (Q u) X := by
    unfold primeCount
    let J := (range X).filter (fun n ↦ n.Prime ∧ A n)
    have hf (u : U) : J.filter (fun n ↦ (n+u.val).Prime) =
        (range X).filter (fun n ↦ n.Prime ∧ Q u n) := by
      ext n
      simp [J,A,Q, and_left_comm, and_comm]
    have h := card_le_card (s := J) (t := ((range X).filter (fun n ↦ n.Prime ∧ C n)) ∪
      (univ.biUnion fun u : U ↦ J.filter fun n ↦ (n+u.val).Prime)) (by
        intro n hn
        obtain ⟨hnX,hnP,ht⟩ := mem_filter.mp hn
        by_cases hc : ∀ u ∈ U, ¬ (n+u).Prime
        · exact mem_union_left _ (mem_filter.mpr ⟨hnX,hnP,ht,hc⟩)
        · push Not at hc
          obtain ⟨u,hu,hp⟩ := hc
          exact mem_union_right _ (mem_biUnion.mpr ⟨⟨u,hu⟩,mem_univ _,mem_filter.mpr ⟨hn,hp⟩⟩))
    have hfina := (h.trans (card_union_le ..)).trans (Nat.add_le_add_left
      ((card_biUnion_le).trans_eq (sum_congr rfl fun u _ ↦ congrArg card (hf u))) _)
    convert hfina using 1 <;> dsimp [J] <;> congr! 6
  have hmono (X : ℕ) : primeCount C X ≤ primeCount A X := by
    simpa using primeCount_le_add (P := C) (Q := A) ∅ (fun _ _ _ h ↦ h.1) X
  apply squeeze_zero' _ _ (show Tendsto
    (fun X : ℕ ↦ ∑ u : U, (primeCount (Q u) X : ℝ) * log X ^ T.card / X) atTop (𝓝 0) by
      simpa using tendsto_finsetSum univ (fun u _ ↦ hlim u))
  · filter_upwards [eventually_ge_atTop 1] with X hx
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono X))
      (pow_nonneg (log_nonneg (by exact_mod_cast hx)) _)) X.cast_nonneg
  · filter_upwards [eventually_ge_atTop 1] with X hx
    rw [← sum_div, ← sum_mul]
    apply div_le_div_of_nonneg_right _ X.cast_nonneg
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (log_nonneg (by exact_mod_cast hx)) _)
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast hcut X

/-- Fixed positive Hardy–Littlewood main terms survive removing any finite
set of unwanted offsets, with the very same limiting constant. -/
theorem tendsto_cleanPattern_of_mainTerm (T U : Finset ℕ) (hdis : Disjoint T U) (c : ℝ)
    (h : Tendsto (fun X : ℕ ↦ (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) X : ℝ) *
      log X ^ T.card / X) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ ↦ (primeCount (cleanPattern T U) X : ℝ) * log X ^ T.card / X)
      atTop (𝓝 c) := by
  simpa [sub_mul, sub_div] using h.sub (tendsto_cleanPattern_loss T U hdis)

/-- Among prime starts satisfying a fixed condition with positive main term
of any fixed logarithmic order, bounded discounted gap tails have relative
frequency zero. -/
theorem tendsto_bounded_fraction_of_lower (A : ℕ → Prop) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ᶠ X : ℕ in atTop, c ≤ (primeCount A X : ℝ) * log X ^ r / X) (B : ℝ) :
    Tendsto (fun X : ℕ ↦ (primeCount (fun p ↦ A p ∧ boundedStarts B p) X : ℝ) /
      primeCount A X) atTop (𝓝 0) := by
  let Q := fun p ↦ A p ∧ boundedStarts B p
  obtain ⟨C,hC⟩ := boundedGapSieveRate_proof B r
  have hm (X : ℕ) : primeCount Q X ≤ primeCount (boundedStarts B) X := by
    simpa using primeCount_le_add (P := Q) (Q := boundedStarts B) ∅ (fun _ _ _ h ↦ h.2) X
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun X : ℕ ↦ (primeCount Q X : ℝ)*log X^r/X) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun X : ℕ ↦ C / log X) _ _ (tendsto_const_nhds.div_atTop hlog)
    · filter_upwards [eventually_ge_atTop 2] with X hX
      have hl := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1:ℝ) ≤ X)
      positivity
    · filter_upwards [hC, eventually_ge_atTop 2] with X hC hX
      have hl := log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ) < X)
      apply (le_div_iff₀ hl).mpr
      calc
        _ = (primeCount Q X : ℝ) * log X^(r+1) / X := by rw [pow_succ]; ring
        _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hm X) (pow_nonneg hl.le _)) X.cast_nonneg).trans hC
  apply squeeze_zero' (g := fun X : ℕ ↦ ((primeCount Q X : ℝ)*log X^r/X) / c)
    (Eventually.of_forall fun X ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    (by simpa using hz.div_const c)
  filter_upwards [hA, eventually_ge_atTop 2] with X hden hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hlogX := log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  change (primeCount Q X : ℝ) / primeCount A X ≤ _
  calc
    _ = ((primeCount Q X : ℝ)*log X^r/X) / ((primeCount A X : ℝ)*log X^r/X) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hc hden

/-- A positive lower normalized count forces genuine starts above every threshold. -/
theorem unbounded_starts_of_lower (A : ℕ → Prop) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ᶠ X : ℕ in atTop, c ≤ (primeCount A X : ℝ) * log X^r/X) (N : ℕ) :
    ∃ n ≥ N, n.Prime ∧ A n := by
  by_contra! no
  have hbound (X : ℕ) : primeCount A X ≤ N := by
    unfold primeCount
    apply (card_le_card (t := range N) _).trans_eq (card_range _)
    intro n hn
    obtain ⟨_, hp, h⟩ := (by simpa only [mem_filter] using hn : n ∈ range X ∧ n.Prime ∧ A n)
    exact mem_range.mpr (by by_contra! hn'; exact no n hn' hp h)
  have hsmall : Tendsto (fun X : ℕ ↦ log X ^ r / X) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (r:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hN := hsmall.const_mul (N:ℝ)
  rw [mul_zero] at hN
  obtain ⟨X,hcX,hNX,hX⟩ := (hA.and ((hN.eventually_lt_const hc).and
    (eventually_ge_atTop 1))).exists
  have hl := log_nonneg (by exact_mod_cast hX : (1:ℝ) ≤ X)
  rw [mul_div_assoc] at hcX
  exact (not_lt_of_ge (hcX.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound X)
    (show 0 ≤ log X ^ r / X by positivity)))) hNX

/-- A fixed lower bound for the base tuple is enough to enforce finitely
many forbidden shifts at arbitrarily late genuine primes. -/
theorem unbounded_cleanPattern_of_lower (T U : Finset ℕ) (hdis : Disjoint T U) {c : ℝ}
    (hc : 0 < c) (hbase : ∀ᶠ X : ℕ in atTop, c ≤
      (primeCount (fun n ↦ ∀ a ∈ T, (n+a).Prime) X : ℝ) * log X ^ T.card / X) (N : ℕ) :
    ∃ n ≥ N, n.Prime ∧ cleanPattern T U n := by
  apply unbounded_starts_of_lower _ T.card (c := c/2) (by positivity) _ N
  filter_upwards [hbase, (tendsto_cleanPattern_loss T U hdis).eventually_lt_const
    (show 0 < c/2 by positivity)] with X hlo herr
  simp only [sub_mul, sub_div] at herr
  linarith

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.tendsto_cleanPattern_of_mainTerm
#print axioms RokickiConstant.PrimeTupleSelberg.tendsto_bounded_fraction_of_lower
