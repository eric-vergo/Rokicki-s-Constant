/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketCode
import research.PrimeDifferenceCutoff

/-! # Controlling the packets with and without large divisor factors -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg PNT PrimeGapDensity

/-- Discard starts if any prime in the packet starts a pair with high divisor loss. -/
def controlled (h H : ℕ) (R : ℝ) (i : ℕ) : Prop :=
  ∀ j ∈ range (h+1), ¬badAnchor H R (allPrime (i+j))

private theorem prime_injection {I : Finset ℕ} {N j : ℕ} (hj : j ≤ N)
    (hi : I ⊆ Ico N (2*N)) (P : ℕ → Prop) (hp : ∀ i ∈ I, P (allPrime (i+j))) :
    I.card ≤ primeCount P (allPrime (3*N)) := by
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold primeCount
  refine card_le_card_of_injOn (fun i ↦ allPrime (i+j)) ?_ ?_
  · intro i h
    have := (mem_Ico.mp (hi h)).2
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨hm (by omega), Nat.prime_nth_prime _, hp i h⟩
  · intro _ _ _ _ he
    exact Nat.add_right_cancel (hm.injective he)

open Classical in
theorem uncontrolled_count (N h H : ℕ) (hh : h ≤ N) (R : ℝ) :
    ((Ico N (2*N)).filter fun i ↦ ¬controlled h H R i).card ≤
      (h+1) * primeCount (badAnchor H R) (allPrime (3*N)) := by
  let S (j : ℕ) := (Ico N (2*N)).filter fun i ↦ badAnchor H R (allPrime (i+j))
  have ht (j) (hj : j ∈ range (h+1)) :
      (S j).card ≤ primeCount (badAnchor H R) (allPrime (3*N)) :=
    prime_injection (show j ≤ N from (Nat.le_of_lt_succ (mem_range.mp hj)).trans hh)
      (filter_subset _ _) _ fun _ hi ↦ (mem_filter.mp hi).2
  refine (card_le_card (t := (range (h+1)).biUnion S) ?_).trans
    ((card_biUnion_le ..).trans ((sum_le_sum ht).trans_eq (by simp)))
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  unfold controlled at hb
  push Not at hb
  obtain ⟨j,hj,hp⟩ := hb
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hp⟩⟩

private theorem controlled_weight {i h H : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (hb : primeOffset i h ≤ H) (hc : controlled h H R i) :
    ∏ d ∈ differences (packetTuple h i), tripleLoss d ≤ R^((h+1)^2) := by
  let T := packetTuple h i
  have ht : (differences T).card ≤ (h+1)^2 := by
    refine (card_le_card (erase_subset ..)).trans (card_image_le.trans ?_)
    rw [card_product, packetTuple_card, sq]
  refine le_trans ?_ (pow_le_pow_right₀ hR ht)
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ hd ↦ zero_le_one.trans (one_le_tripleLoss (difference_pos hd))) ?_
  intro d hd
  by_contra! hbig
  have hp := difference_pos hd
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp (mem_erase.mp hd).2
  change a-b=d at he
  obtain ⟨ha,hb'⟩ := mem_product.mp hab
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hb'
  obtain ⟨k,hk,hk'⟩ := mem_image.mp ha
  have hu := ((offset_mono i).monotone (Nat.le_of_lt_succ (mem_range.mp hk))).trans hb
  apply hc j hj
  refine ⟨d,mem_Ioc.mpr ⟨hp,by change primeOffset i k = a at hk'; omega⟩,hbig,?_⟩
  change primeOffset i j = b at hj'
  change primeOffset i k = a at hk'
  rw [show allPrime (i+j)+d = allPrime (i+k) by
    have := offset_add i k
    have := offset_add i j
    omega]
  exact Nat.prime_nth_prime _

theorem controlled_tuple_count (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, ∀ R : ℝ, 1 ≤ R →
      ∀ I : Finset ℕ, I ⊆ Ico N (2*N) →
      (∀ i ∈ I, primeOffset i h ≤ H) →
      (∀ i ∈ I, controlled h H R i) →
      (I.card : ℝ) * log N^h ≤
        ((I.image (packetTuple h)).card : ℝ) * (C*N*R^((h+1)^2)) := by
  classical
  obtain ⟨C,hC,hp⟩ := shell_tuple_bound h
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,eventually_gt_atTop 1] with N hN hn H R hR I hi hb hc
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hr := zero_lt_one.trans_le hR
  let J := I.image (packetTuple h)
  let Q (T : Finset ℕ) (p : ℕ) := ∀ a ∈ T, (p+a).Prime
  let X := allPrime (3*N)
  have hu : I.card ≤ ∑ T ∈ J, primeCount (Q T) X := by
    refine le_trans ?_ (primeCount_exists_le J Q X)
    refine prime_injection (Nat.zero_le N) hi _ fun i hi' ↦ ?_
    exact ⟨_,mem_image_of_mem (packetTuple h) hi',packetTuple_prime i h⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (pow_nonneg hx.le h)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  have ht (T) (hT : T ∈ J) : (primeCount (Q T) X : ℝ) * log N^h ≤ C*N*R^((h+1)^2) := by
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hT
    exact (hN _ (packetTuple_card _ _)).trans (mul_le_mul_of_nonneg_left
      (controlled_weight hR (hb i hi') (hc i hi')) (by positivity))
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

theorem controlled_count (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, ∀ R : ℝ, 1 ≤ R →
      ∀ S I : Finset ℕ, I ⊆ Ico N (2*N) →
      (∀ i ∈ I, primeOffset i (t+1) ≤ H) →
      (∀ i ∈ I, controlled (t+1) H R i) →
      (∀ i ∈ I, blockNumerator i (t+1) ∈ S) →
      (I.card : ℝ) * log N^(t+1) ≤
        ((H:ℝ)+1)^t * S.card * (C*N*R^((t+1+1)^2)) := by
  obtain ⟨C,hC,hp⟩ := controlled_tuple_count (t+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with N hN H R hR S I hi hb hc hs
  have hr := zero_lt_one.trans_le hR
  refine (hN H R hR I hi hb hc).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast packetTuple_count t H S I hb hs)
    (by positivity)

end RokickiConstant.GapCarry
