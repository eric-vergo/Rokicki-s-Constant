/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SkipPairTargets

/-! # Ordered pair estimates for colors and height-separated starts -/

open Real Finset

namespace RokickiConstant.GapWords

theorem pairCount_mono {R T : ℕ → ℕ → Prop} {S U : Finset ℕ} (hs : S ⊆ U)
    (h : ∀ m ∈ S, ∀ n ∈ S, R m n → T m n) : pairCount S R ≤ pairCount U T := by
  classical
  unfold pairCount
  refine le_trans (sum_le_sum (g := fun m ↦ ((U.filter (T m)).card : ℝ)) ?_)
    (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  intro m hm
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs hn, h m hm n hn hp⟩

/-- A code in a finite alphabet forces collisions even if its fibers
have very unequal sizes. -/
theorem card_sq_le_pairCount {α : Type} [Fintype α] (f : ℕ → α)
    (S : Finset ℕ) (R : ℕ → ℕ → Prop)
    (h : ∀ m ∈ S, ∀ n ∈ S, f m = f n → R m n) :
    (S.card : ℝ) ^ 2 ≤ Fintype.card α * pairCount S R := by
  classical
  let C (a : α) := ((S.filter fun m ↦ f m = a).card : ℝ)
  have hc (F : α → ℝ) : ∑ m ∈ S, F (f m) = ∑ a, C a * F a := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ ↦ mem_univ _)]
    apply sum_congr rfl
    intro a _
    rw [show C a * F a = ∑ _m ∈ S.filter (fun m ↦ f m = a), F a by simp [C]]
    exact sum_congr rfl fun m hm ↦ congrArg F (mem_filter.mp hm).2
  have hs : (S.card : ℝ) = ∑ a, C a := by simpa using hc (fun _ ↦ 1)
  have he : ∑ a, C a ^ 2 ≤ pairCount S R := by
    simp_rw [sq]
    rw [← hc C]
    refine sum_le_sum fun m hm ↦ Nat.cast_le.mpr (card_le_card ?_)
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, h m hm n hn hp.symm⟩
  rw [hs]
  simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := C)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem stripPairs_le_pairCount (j : ℕ) (S : Finset ℕ) (R : ℕ → ℕ → Prop) :
    stripPairs j S R ≤ pairCount S R := by
  classical
  refine sum_le_sum fun m _ ↦ Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hs, h, _⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs, h⟩

/-- At most 2j³+1 starting primes lie within j³ of any fixed prime. -/
theorem pairCount_le_stripPairs (j : ℕ) (S : Finset ℕ) (R : ℕ → ℕ → Prop) :
    pairCount S R ≤ stripPairs j S R + S.card * (2 * (j : ℝ) ^ 3 + 1) := by
  classical
  rw [pairCount, stripPairs, show (S.card : ℝ) * (2 * j ^ 3 + 1) =
    ∑ _m ∈ S, (2 * (j : ℝ) ^ 3 + 1) by simp [mul_add], ← sum_add_distrib]
  apply sum_le_sum
  intro m _
  let A := S.filter fun n ↦ R m n ∧
    (oddPrime m + j ^ 3 < oddPrime n ∨ oddPrime n + j ^ 3 < oddPrime m)
  let B := (S.filter (R m)) \ A
  have hs : S.filter (R m) ⊆ A ∪ B := by unfold B; grind
  have hi : B.image oddPrime ⊆ Icc (oddPrime m - j ^ 3) (oddPrime m + j ^ 3) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨hn, ha⟩ := mem_sdiff.mp hn
    obtain ⟨hn, hr⟩ := mem_filter.mp hn
    simp [A, hn, hr] at ha
    exact mem_Icc.mpr (by omega)
  have hb := card_le_card hi
  rw [card_image_of_injective _ oddPrime_strictMono.injective, Nat.card_Icc] at hb
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show B.card ≤ 2 * j ^ 3 + 1 by omega) _))

theorem pairCount_exactMatch (j : ℕ) (S : Finset ℕ) :
    pairCount S (exactMatch j) = keptPairs (fun i ↦ (rokickiDigit i : Bit)) j S := by
  classical
  rw [keptPairs_eq_sum]
  unfold pairCount exactMatch keptCount
  apply sum_congr rfl
  intro m _
  congr 2
  ext n
  simp [eq_comm]

end RokickiConstant.GapWords
