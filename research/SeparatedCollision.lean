/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SeparatedCollisionTargets

/-! # Normality from counts of disjoint matching intervals -/

open Real Filter Topology Finset

namespace RokickiConstant.GapWords

theorem keptPairs_eq_sum (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) :
    keptPairs d K S = ∑ m ∈ S, (keptCount d (block d K m) S : ℝ) := by
  classical
  unfold keptPairs
  simp_rw [sq]
  have he (w : Word K) : (keptCount d w S : ℝ) =
      ∑ m ∈ S, if block d K m = w then (1 : ℝ) else 0 := by
    simp [keptCount]
  calc
    _ = ∑ w : Word K, ∑ m ∈ S, (if block d K m = w then (1 : ℝ) else 0) *
        keptCount d w S := by
      apply sum_congr rfl
      intro w _
      rw [← sum_mul, ← he]
    _ = _ := by rw [sum_comm]; simp [ite_mul]

theorem separatedPairs_le_keptPairs (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) :
    separatedPairs d K S ≤ keptPairs d K S := by
  rw [keptPairs_eq_sum]
  refine sum_le_sum fun m _ ↦ Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hs, he, _⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs, he⟩

/-- Dropping intersecting pairs saves at most twice the word length per start. -/
theorem keptPairs_le_separatedPairs (d : ℕ → Bit) (K : ℕ) (S : Finset ℕ) :
    keptPairs d K S ≤ separatedPairs d K S + S.card * (2 * (K : ℝ)) := by
  rw [keptPairs_eq_sum, separatedPairs,
    show (S.card : ℝ) * (2 * K) = ∑ _m ∈ S, 2 * (K : ℝ) by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro m _
  let A := S.filter fun n ↦ block d K n = block d K m ∧ (m + K ≤ n ∨ n + K ≤ m)
  have hs : (S.filter fun n ↦ block d K n = block d K m) ⊆ A ∪ Ico (m - K) (m + K) := by
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    by_cases h : m + K ≤ n ∨ n + K ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, he, h⟩)
    · exact mem_union_right _ (mem_Ico.mpr (by omega))
  have hi : (Ico (m - K) (m + K)).card ≤ 2 * K := by rw [Nat.card_Ico]; omega
  exact_mod_cast (show keptCount d (block d K m) S ≤ A.card + 2 * K from
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hi _)))

theorem separatedDyadic.trimmed {d : ℕ → Bit} (h : separatedDyadic d) : trimmedDyadic d := by
  obtain ⟨S, hs, hr, hb⟩ := h
  refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
  have ht := (tendsto_exp_mul_div_rpow_atTop 1 _ (half_pos hc)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb _ (half_pos hc), ht.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with j hj htj hpos
  simp only [Function.comp_apply, rpow_one] at htj
  have he := (le_div_iff₀ (by positivity : 0 < (j : ℝ))).mp htj
  have h2 : 2 ≤ exp (c / 2 * j) := by
    have : 1 ≤ (j : ℝ) := by exact_mod_cast hpos
    linarith
  have hn : ((S j).card : ℝ) ≤ 2 ^ j := by
    exact_mod_cast (card_le_card (hs j)).trans_eq (card_range _)
  refine (keptPairs_le_separatedPairs d j (S j)).trans
    ((add_le_add hj (mul_le_mul hn he (by positivity) (by positivity))).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show exp (c * j) = exp (c / 2 * j) * exp (c / 2 * j) by
    rw [← exp_add]; congr 1; ring]
  nlinarith

theorem separatedDyadicLaw_proof (d : ℕ → Bit) : separatedDyadicLaw d := by
  refine ⟨⟨separatedDyadic.trimmed, ?_⟩, fun h ↦ h.trimmed.typical.diagonal.normal⟩
  rintro ⟨S, hs, hr, hb⟩
  refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
  filter_upwards [hb c hc] with j hj
  exact (separatedPairs_le_keptPairs d j (S j)).trans hj

/-- A sufficient pair estimate using only disjoint odd-prime intervals. -/
theorem isNormal_rokickiConstant_of_separatedDyadic
    (h : separatedDyadic (fun i ↦ (rokickiDigit i : Bit))) : rokickiConstant.IsNormal 2 :=
  isNormal_rokickiConstant_of_trimmedDyadic h.trimmed

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.separatedDyadicLaw_proof
#print axioms RokickiConstant.GapWords.isNormal_rokickiConstant_of_separatedDyadic
