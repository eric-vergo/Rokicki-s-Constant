/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SkipThreshold

/-! # Erasing consecutiveness makes the prime-strip bound false -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

private theorem residue_eq {m n : ℕ} (h : (rokickiDigit m : Bit) = (rokickiDigit n : Bit)) :
    oddPrime m % 4 = oddPrime n % 4 := by
  rcases oddPrime_mod_four m with hm | hm <;> rcases oddPrime_mod_four n with hn | hn
  all_goals try exact hm.trans hn.symm
  all_goals
    unfold oddPrime at hm hn
    norm_num [rokickiDigit, hm, hn] at h

private theorem selected_primes {m j : ℕ} (h : shortStrip j m)
    (f : Fin (j - 1) ↪o Fin (j - 1 + j)) :
    ∃ A : Finset ℕ, A ⊆ Ioc (oddPrime m) (oddPrime m + j ^ 3) ∧
      ∃ hA : A.card = j - 1, (∀ p ∈ A, Nat.Prime p) ∧
        ∀ i, A.orderEmbOfFin hA i = oddPrime (m + 1 + (f i).val) := by
  let g (i : Fin (j - 1)) := oddPrime (m + 1 + (f i).val)
  have hg : StrictMono g := fun i k h ↦
    oddPrime_strictMono (Nat.add_lt_add_left (f.strictMono h) _)
  have hc : (univ.image g).card = j - 1 := by
    rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
  refine ⟨univ.image g, ?_, hc, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have hi := (f i).isLt
    exact mem_Ioc.mpr ⟨oddPrime_strictMono (by omega : m < m + 1 + (f i).val),
      (oddPrime_strictMono.monotone (by omega : m + 1 + (f i).val ≤ m + 2 * j)).trans h⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact prime_oddPrime _
  · intro i
    exact congrFun (orderEmbOfFin_unique hc (fun a ↦ mem_image_of_mem g (mem_univ a)) hg).symm i

/-- In a short strip, skipping up to j successor positions per stream
produces an actual ordered prime tuple in the height interval. -/
theorem skippedMatch_of_skipMatch {m n j : ℕ} (hm : shortStrip j m) (hn : shortStrip j n)
    (h : skipMatch (fun i ↦ (rokickiDigit i : Bit)) j j m n) : skippedMatch j m n := by
  obtain ⟨h0, f, g, he⟩ := h
  obtain ⟨A, hA, ha, hpa, ea⟩ := selected_primes hm f
  obtain ⟨B, hB, hb, hpb, eb⟩ := selected_primes hn g
  refine ⟨residue_eq h0, A, B, hA, hB, ha, hb, hpa, hpb, fun i ↦ ?_⟩
  rw [ea, eb]
  exact residue_eq (he i)

/-- Even the existence of one matching pair of offset lists per pair
of starts is too weak to replace consecutiveness. -/
theorem not_stripDyadic_skippedMatch : ¬stripDyadic skippedMatch := by
  intro h
  obtain ⟨S, hs, hu, hr, hb⟩ := h.restore
  have ht : skipDyadic (fun i ↦ (rokickiDigit i : Bit)) (fun j ↦ j) := by
    refine ⟨S, hs, hr, fun c hc ↦ ?_⟩
    filter_upwards [hb c hc] with j hj
    exact (pairCount_mono (Subset.rfl : S j ⊆ S j)
      (fun m hm n hn ↦ skippedMatch_of_skipMatch (hu j m hm) (hu j n hn))).trans hj
  obtain ⟨j, hj, he⟩ := ((eventually_gt_atTop 0).and
    (ht.sublinear.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  simp [(by positivity : (j : ℝ) ≠ 0)] at he

theorem primeStripLaw_proof : primeStripLaw :=
  ⟨stripDyadic_iff_trimmedDyadic, isNormal_rokickiConstant_of_stripDyadic, not_stripDyadic_skippedMatch⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.primeStripLaw_proof
