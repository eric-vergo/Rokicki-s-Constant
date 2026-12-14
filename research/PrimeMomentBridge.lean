/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeMomentSparseTargets

/-! # From marked selections to covered consecutive words -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

noncomputable def covered (K B N : ℕ) : Finset ℕ :=
  (range N).filter fun m ↦ oddPrime (m + K) ≤ oddPrime m + width B N

private theorem embedding_refl (r : ℕ) (f : Fin r ↪o Fin (r + 0)) :
    f = (OrderIso.refl (Fin r)).toOrderEmbedding := by
  have he (g : Fin r ↪o Fin r) : g = univ.orderEmbOfFin (by simp : (univ : Finset (Fin r)).card = r) :=
    orderEmbOfFin_unique' _ (fun _ ↦ mem_univ _)
  exact (he f).trans (he _).symm

private theorem selection_zero (r m : ℕ) :
    selection (d := 0) m ((OrderIso.refl (Fin r)).toOrderEmbedding) =
      block (fun i ↦ (rokickiDigit i : Bit)) (r + 2) m := by
  funext i
  unfold selection block
  split_ifs <;> simp only [OrderIso.coe_toOrderEmbedding, OrderIso.refl_apply] <;> congr 2 <;> omega

theorem excess_zero {r : ℕ} (w : Word (r + 2)) (B N : ℕ) :
    excess w B N 0 =
      ((keptCount (fun i ↦ (rokickiDigit i : Bit)) w (covered (r + 1) B N) : ℝ) -
        (covered (r + 1) B N).card * (1 / 2 ^ (r + 2) : ℝ)) / N := by
  classical
  unfold excess
  simp only [Nat.add_zero]
  rw [← sum_filter]
  have he : (univ : Finset (Fin r ↪o Fin r)) = {(OrderIso.refl (Fin r)).toOrderEmbedding} := by
    ext f
    simp [embedding_refl r f]
  simp only [he, sum_singleton, selection_zero, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp [keptCount, covered]

/-- Uniform domination among covered starts, normalized by all N starts. -/
theorem covered_bound {r B : ℕ} {w : Word (r + 2)}
    (hb : balancedSelections w B) (hg : geometricEnvelope w B) :
    ∀ᶠ N in atTop, (keptCount (fun i ↦ (rokickiDigit i : Bit)) w
      (covered (r + 1) B N) : ℝ) / N ≤ 2 / 2 ^ (r + 2) := by
  have ht := geometricInversion_proof (fun N ↦ width B N + 1) (excess w B)
    (fun _ ↦ Nat.succ_pos _) hb hg
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ (r + 2))),
    eventually_gt_atTop 0] with N hn hp
  have hc : ((covered (r + 1) B N).card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card (show covered (r + 1) B N ⊆ range N from filter_subset _ _)).trans_eq
      (card_range _)
  rw [excess_zero, div_le_iff₀ (by positivity)] at hn
  rw [div_le_iff₀ (by positivity)]
  rw [show (2 : ℝ) / 2 ^ (r + 2) = 2 * (1 / 2 ^ (r + 2)) by ring]
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (r + 2))]

private theorem span_sum (K N : ℕ) :
    ∑ m ∈ range N, (oddPrime (m + K) - oddPrime m) ≤ K * oddPrime (N + K) := by
  have h := (sum_range_add oddPrime K N).symm.trans
    (by rw [Nat.add_comm K N, sum_range_add oddPrime N K])
  have hu : ∑ m ∈ range K, oddPrime (N + m) ≤ K * oddPrime (N + K) := by
    simpa using sum_le_card_nsmul (range K) (fun m ↦ oddPrime (N + m)) (oddPrime (N + K))
      (fun m hm ↦ oddPrime_strictMono.monotone (Nat.add_le_add_left (mem_range.mp hm).le _))
  have he : ∑ m ∈ range N, (oddPrime (m + K) - oddPrime m) +
      ∑ m ∈ range N, oddPrime m = ∑ m ∈ range N, oddPrime (m + K) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ Nat.sub_add_cancel
      (oddPrime_strictMono.monotone (Nat.le_add_right m K))
  simp_rw [Nat.add_comm K] at h
  omega

theorem missed_bound (K B : ℕ) :
    ∀ᶠ N in atTop, (N - (covered K B N).card) * B ≤ 32 * K * N := by
  filter_upwards [eventually_ge_atTop (2 ^ (K + 2))] with N hN
  let j := Nat.log 2 N + 1
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le hN
  have hj : K + 2 ≤ j := Nat.le_succ_of_le
    ((Nat.le_log_iff_pow_le (by decide) hp.ne').2 hN)
  have hn : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hm : 2 ^ j ≤ 2 * N := by
    rw [show j = Nat.log 2 N + 1 from rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ hp.ne'
  have hx : oddPrime (N + K) ≤ 16 * (2 * N) * j :=
    (oddPrime_strictMono.monotone (by omega : N + K ≤ 2 ^ j + 2 * j)).trans
      ((oddPrime_guard_le j (by omega)).trans (by gcongr))
  let A := range N \ covered K B N
  have ha : A.card = N - (covered K B N).card := by
    unfold A
    rw [card_sdiff_of_subset (show covered K B N ⊆ range N from filter_subset _ _),
      card_range]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j)
  rw [← ha, mul_assoc]
  calc
    A.card * (B * j) = ∑ _m ∈ A, B * j := by simp
    _ ≤ ∑ m ∈ A, (oddPrime (m + K) - oddPrime m) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hm
      have hh : ¬oddPrime (m + K) ≤ oddPrime m + B * j := fun h ↦ hn (mem_filter.mpr ⟨hm,h⟩)
      omega
    _ ≤ ∑ m ∈ range N, (oddPrime (m + K) - oddPrime m) := sum_le_sum_of_subset sdiff_subset
    _ ≤ _ := ((span_sum K N).trans (Nat.mul_le_mul_left K hx)).trans_eq (by ring)

end RokickiConstant.MarkedMoments
