/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.WordMultiplicityTargets

/-! # Many starts must have large word multiplicity in any biased sample -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

/-- Enlarging the sample preserves each start already above a fixed threshold. -/
theorem heavyStarts_mono (d : ℕ → Bit) (K : ℕ) {N N' : ℕ} {T T' : ℝ}
    (hN : N ≤ N') (ht : T' ≤ T) : heavyStarts d K N T ≤ heavyStarts d K N' T' := by
  apply card_le_card
  intro m hm
  obtain ⟨hm, hc⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨range_mono hN hm, ht.trans_lt (hc.trans_le ?_)⟩
  exact_mod_cast (card_le_card (filter_subset_filter _ (range_mono hN)) :
    count d (block d K m) N ≤ count d (block d K m) N')

private theorem heavyStarts_eq (d : ℕ → Bit) (K N : ℕ) (T : ℝ) :
    (heavyStarts d K N T : ℝ) =
      ∑ w : Word K, if T < (count d w N : ℝ) then (count d w N : ℝ) else 0 := by
  have h := sum_by_word d (fun w : Word K ↦ if T < (count d w N : ℝ) then 1 else 0) N
  simpa [heavyStarts, ← sum_filter] using h

private theorem tilt_bound (n T B x a : ℝ) (hn : 0 ≤ n) (ht : 0 ≤ T)
    (hx : x ≤ B) (ha : 0 ≤ a) :
    n * x ≤ n * a + (if T < n then n else 0) * B + T * exp (-a) * exp x := by
  split
  · exact (mul_le_mul_of_nonneg_left hx hn).trans
      ((le_add_of_nonneg_left (mul_nonneg hn ha)).trans (le_add_of_nonneg_right (by positivity)))
  · rename_i h
    rw [zero_mul, add_zero, mul_assoc, ← exp_add]
    have hs : x - a ≤ exp (-a + x) := by linarith [add_one_le_exp (-a + x)]
    have hh := mul_le_mul_of_nonneg_left hs hn
    linarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (exp_pos (-a + x)).le]

private theorem extend_score (d : ℕ → Bit) {L : ℕ} (a : Word L) (M : ℕ) {K : ℕ}
    (hK : M * L ≤ K) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ F : Word K → ℝ, (∀ w, |F w| ≤ M) ∧
      (∀ m, F (block d K m) = chunkScore a M (block d (M * L) m)) ∧
      (∑ w, exp (t * F w)) ≤ 2 ^ K * exp (t ^ 2 * M) := by
  induction K, hK using Nat.le_induction with
  | base => exact ⟨_, abs_chunkScore_le a M, fun _ ↦ rfl, chunkScore_exp a M ht⟩
  | succ K _ ih =>
    obtain ⟨F, hF, hblock, he⟩ := ih
    refine ⟨fun w ↦ F (Fin.init w), fun w ↦ hF _, hblock, ?_⟩
    rw [← (Fin.snocEquiv (fun _ : Fin (K + 1) ↦ Bit)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.init_snoc, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [pow_succ' (2 : ℝ) K, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by norm_num)

private theorem sum_tilt_bound (d : ℕ → Bit) {K : ℕ} (F : Word K → ℝ) (N M : ℕ)
    (hF : ∀ w, |F w| ≤ M)
    {T t b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    t * (∑ m ∈ range N, F (block d K m)) ≤
      N * b + heavyStarts d K N T * (|t| * M) +
      T * exp (-b) * ∑ w, exp (t * F w) := by
  have hc : (N : ℝ) = ∑ w : Word K, (count d w N : ℝ) := by
    simpa using sum_by_word d (fun _ : Word K ↦ (1 : ℝ)) N
  rw [sum_by_word, heavyStarts_eq]
  nth_rw 1 [show (N : ℝ) * b = _ from congrArg (· * b) hc]
  rw [mul_sum, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [mul_left_comm]
  apply tilt_bound _ _ _ _ _ (by positivity) hT _ hb
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _))

/-- After the boundary loss, the bias still forces at least δ/8 of all starts
above an exponentially inflated multiple of the uniform count per word. -/
theorem heavyStartsLaw_proof (d : ℕ → Bit) : heavyStartsLaw d := by
  intro L a N M K δ T hK hN hδ hδ₁ hsize hb hM hT hcap
  let B := ∑ m ∈ range N, chunkScore a M (block d (M * L) m)
  let t := if 0 ≤ B then δ / 8 else -(δ / 8)
  let b := δ ^ 2 * M / 32
  have ht : |t| = δ / 8 := by
    unfold t
    split <;> simp [abs_of_pos (by positivity : 0 < δ / 8)]
  have hBt : t * B = δ / 8 * |B| := by
    unfold t
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith)]; ring
  have hscore : M * δ * N / 2 ≤ |B| := abs_sum_chunkScore_ge d a N M hN hsize hb
  obtain ⟨F, hF, he, hmoment⟩ := extend_score d a M hK (t := t) (by rw [ht]; linarith)
  have hsum : T * exp (-b) * (∑ w, exp (t * F w)) ≤ N := by
    calc
      _ ≤ T * exp (-b) * (2 ^ K * exp (t ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ = (T * 2 ^ K) * (exp (-b) * exp (t ^ 2 * M)) := by ring
      _ ≤ (N * exp (δ ^ 2 * M / 128)) * (exp (-b) * exp (t ^ 2 * M)) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ ≤ N := by
        rw [mul_assoc, ← exp_add, ← exp_add]
        apply mul_le_of_le_one_right (by positivity)
        rw [exp_le_one_iff, ← sq_abs t, ht]
        dsimp [b]
        linarith
  have hh := sum_tilt_bound d F N M hF (t := t) (b := b) hT (by unfold b; positivity)
  simp only [he] at hh
  change t * B ≤ _ at hh
  rw [ht, hBt] at hh
  have hm : (0 : ℝ) < M := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) he]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < δ / 8 * M)).mp
  dsimp [b] at hh
  linarith [mul_le_mul_of_nonneg_left hscore hδ.le,
    mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg N)]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.heavyStartsLaw_proof
