/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SparseWalshMoment

/-! # Sign products with arbitrarily sparse orders detect normality -/

open Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords

namespace Sparse

private theorem spread_shift {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) {M : ℕ} (hm : 0 < M) (D : ℕ) :
    Tendsto (fun N ↦ mean (spread f D M) N - mean f N) atTop (𝓝 0) := by
  have h (a : ℕ) : Tendsto (fun N ↦ mean (fun m ↦ f (m+a)) N - mean f N)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2*a:ℝ))
    filter_upwards with N
    have hb (n : ℕ) : |∑ i ∈ range a, f (n+i)| ≤ a :=
      (abs_sum_le_sum_abs _ _).trans (by
        simpa using sum_le_sum fun i (_ : i ∈ range a) ↦ hf (n+i))
    have ht := (sum_range_add f a N).symm.trans
      (by rw [Nat.add_comm a N,sum_range_add f N a])
    simp_rw [Nat.add_comm a] at ht
    rw [mean,mean,← sub_div,Real.norm_eq_abs,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (∑ m ∈ range N, f (m+a)) - ∑ m ∈ range N, f m =
      (∑ i ∈ range a, f (N+i)) - ∑ i ∈ range a, f i by linarith]
    have h₀ := hb 0
    simp only [Nat.zero_add] at h₀
    exact (abs_sub _ _).trans (by linarith [hb N])
  have hs := (tendsto_finsetSum (univ : Finset (Fin M)) fun i _ ↦ h (D*i.val)).div_const (M:ℝ)
  simp only [sum_const_zero,zero_div] at hs
  refine hs.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
  rw [mul_div_cancel_left₀ _ (by positivity : (M:ℝ) ≠ 0)]
  simp only [mean,spread,← sum_div,div_div]
  rw [sum_comm,mul_comm]

/-- Vanishing means on products of k distinct translates force the initial
mean to vanish for even k. -/
theorem mean_zero {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    {k : ℕ} (he : Even k) (D : ℕ)
    (hu : ∀ M : ℕ, ∀ g : Fin k → Fin M, Function.Injective g →
      Tendsto (mean (joint f D g)) atTop (𝓝 0)) :
    Tendsto (mean f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  have hd : 0 < (ε/2)^k/2 := by positivity
  obtain ⟨M,hm,hb⟩ := ((eventually_gt_atTop 0).and
    ((repeat_limit k).eventually (gt_mem_nhds hd))).exists
  let T := univ.filter (fun g : Fin k → Fin M ↦ Function.Injective g)
  have ht := (tendsto_finsetSum T fun g hg ↦ hu M g (mem_filter.mp hg).2).div_const ((M:ℝ)^k)
  simp only [sum_const_zero,zero_div] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.mp (spread_shift hf hm D) (ε/2) (by positivity)] with N hn ha hs
  have hx : |mean (spread f D M) N| < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ k (by positivity)
    rw [he.pow_abs]
    exact (mean_le hf hn hm he D).trans_lt ((add_lt_add ha hb).trans_eq (add_halves _))
  rw [Real.dist_eq,sub_zero] at hs ⊢
  have hy := abs_sub (mean (spread f D M) N) (mean (spread f D M) N - mean f N)
  rw [sub_sub_cancel] at hy
  exact hy.trans_lt ((add_lt_add hx hs).trans_eq (add_halves _))

/-- Coding separated translates by a disjoint union of shifted offset sets. -/
theorem combine {J : Finset ℕ} (hj : J.Nonempty) {k M : ℕ} (g : Fin k → Fin M)
    (hg : Function.Injective g) :
    ∃ I : Finset ℕ, I.card = k * J.card ∧ ∀ x : ℕ → Bit,
      joint (character x J) (J.max' hj + 1) g = character x I := by
  let D := J.max' hj + 1
  let F (i : Fin k) := J.image (D*(g i).val + ·)
  have hp : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,he⟩ := mem_image.mp ht'
    have h₁ : a < D := Nat.lt_succ_of_le (le_max' J a ha)
    have h₂ : b < D := Nat.lt_succ_of_le (le_max' J b hb)
    have h₃ : (g i).val ≠ (g j).val := fun h ↦ hij (hg (Fin.ext h))
    rcases lt_or_gt_of_ne h₃ with h|h
    · have h₄ := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h₄
      omega
    · have h₄ := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h₄
      omega
  refine ⟨univ.biUnion F,?_,?_⟩
  · rw [card_biUnion hp]
    have h (i) : (F i).card = J.card := card_image_of_injective _ (add_right_injective _)
    simp [h]
  · intro x
    funext m
    rw [character,prod_biUnion hp,joint]
    apply prod_congr rfl
    intro i _
    unfold F
    rw [character,prod_image (Set.injOn_of_injective (add_right_injective _))]
    simp only [add_assoc,D]

end Sparse

theorem sparseLaw_proof : sparseLaw := by
  intro S hs x
  rw [normal_iff_bias]
  refine ⟨fun h J hj _ ↦ h J hj,?_⟩
  intro h J hj
  obtain ⟨n,hn,hp,k,hk⟩ := hs (2 * J.card) (by have := card_pos.mpr hj; positivity)
  have he : n = (2*k)*J.card := by rw [hk]; ring
  have hf (m) : |character x J m| ≤ 1 := by simp [character,abs_prod,abs_sign]
  apply Sparse.mean_zero hf (even_two_mul k) (J.max' hj + 1)
  intro M g hg
  obtain ⟨I,hi,he'⟩ := Sparse.combine hj g hg
  have hu := hi.trans he.symm
  rw [he']
  exact h I (card_pos.mp (hu.symm ▸ hp)) (hu.symm ▸ hn)

theorem sparseEvenLaw_proof : sparseEvenLaw := by
  intro S hs x
  let T : Set ℕ := {n | Even n ∧ 2*n ∈ S}
  have ht : meetsMultiples T := by
    intro d hd
    obtain ⟨n,hn,hp,k,hk⟩ := hs (4*d) (by positivity)
    have he : n = 2*(2*(d*k)) := by rw [hk]; ring
    exact ⟨2*(d*k),⟨even_two_mul _,he ▸ hn⟩,Nat.pos_of_mul_pos_left
      (he ▸ hp : 0 < 2*(2*(d*k))),⟨2*k,by ring⟩⟩
  rw [sparseLaw_proof T ht]
  exact ⟨fun h J hj he hn ↦ h J hj ⟨he,hn⟩, fun h J hj hn ↦ h J hj hn.1 hn.2⟩

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.sparseLaw_proof
#print axioms RokickiConstant.DampedRace.sparseEvenLaw_proof
