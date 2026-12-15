/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorDivergenceTargets
import research.PrimeXorKernelScore

/-! # Comparing the unsigned mass with sums at one arithmetic progression -/

open Filter Topology Finset MeasureTheory
namespace RokickiConstant.PrimeXor.Divergence
open MarkedMoments GapWords Kernel

noncomputable def sampled (w : ℝ → ℝ) (j K : ℕ) : ℝ :=
  ∑ d ∈ range K, w (((64*j*d : ℕ) : ℝ))

variable {w : ℝ → ℝ} {j : ℕ}

theorem sample_nonneg (hw : admissible w) (j K : ℕ) : 0 ≤ sampled w j K :=
  sum_nonneg fun _ _ ↦ (hw.2 _ (Nat.cast_nonneg _)).le

private theorem grouped (hw : admissible w) (j K : ℕ) :
    (∑ i ∈ range (64*j*K), w i) ≤ ((64*j : ℕ) : ℝ) * sampled w j K := by
  unfold sampled
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,Finset.sum_range_succ (fun d ↦ w ((64*j*d : ℕ) : ℝ)),
      mul_add]
    refine add_le_add ih ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range (64*j)) fun i _ ↦ hw.1
        (Set.mem_Ici.mpr (Nat.cast_nonneg (64*j*K)))
        (Set.mem_Ici.mpr (Nat.cast_nonneg (64*j*K+i)))
        (Nat.cast_le.mpr (Nat.le_add_right _ _)))

theorem sample_diverges (hw : admissible w) (hi : ¬IntegrableOn w (Set.Ioi 0)) (hj : 0 < j) :
    Tendsto (sampled w j) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨k,hk⟩ : ∃ k, b ≤ sampled w j k := by
    by_contra! hb
    apply hi
    refine hw.1.integrableOn_Ioi_zero_of_summable ?_ (fun t ht ↦ (hw.2 t (Set.mem_Ioi.mp ht).le).le)
    refine summable_of_sum_range_le (c := ((64*j : ℕ) : ℝ)*b)
      (fun _ ↦ (hw.2 _ (Nat.cast_nonneg _)).le) ?_
    intro k
    have h : k ≤ 64*j*k := Nat.le_mul_of_pos_left _ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ ↦ (hw.2 _ (Nat.cast_nonneg _)).le)).trans ?_
    exact (grouped hw j k).trans (mul_le_mul_of_nonneg_left (hb k).le (by positivity))
  filter_upwards [eventually_ge_atTop k] with K hK
  exact hk.trans (sum_le_sum_of_subset_of_nonneg (range_mono hK)
    fun d _ _ ↦ (hw.2 _ (Nat.cast_nonneg _)).le)

theorem tendsto_samples (hj : 0 < j) : Tendsto (fun K ↦ j*K) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ ↦ Nat.le_mul_of_pos_left _ hj) tendsto_id

theorem error_bound (hw : admissible w) (hj : 0 < j) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ K : ℕ in atTop, ∀ S x,
      |physicalScore w S x (j*K) - energy w (statistic S x) (j*K)| ≤
        A / depth (j*K) * sampled w j K := by
  obtain ⟨C,hc,hu⟩ := bucketLaw_proof
  refine ⟨C*((64*j : ℕ) : ℝ)*loss,mul_nonneg (by positivity) loss_nonneg,?_⟩
  filter_upwards [(tendsto_samples hj).eventually hu,(tendsto_samples hj).eventually guard_le,
    eventually_gt_atTop 0] with K hK hg hk S x
  let N := j*K
  let B := 64*j*K
  let f (i : ℕ) := if i < B then w (i:ℝ) else 0
  have hp (i) : 0 ≤ f i := by unfold f; split; exact (hw.2 _ (Nat.cast_nonneg _)).le; exact le_rfl
  have ha : Antitone f := by
    intro i k hik
    by_cases h : k < B
    · unfold f
      rw [ite_eq_left h,ite_eq_left (hik.trans_lt h)]
      exact hw.1 (Set.mem_Ici.mpr (Nat.cast_nonneg i)) (Set.mem_Ici.mpr (Nat.cast_nonneg k))
        (Nat.cast_le.mpr hik)
    exact le_trans (le_of_eq (ite_eq_right h)) (hp i)
  have h₀ (i) (hi : i ∉ range B) : f i = 0 := ite_eq_right (mt mem_range.mpr hi)
  have hs := hK f ha hp (summable_of_ne_finset_zero h₀)
  rw [tsum_eq_sum h₀,sum_congr rfl (show ∀ i ∈ range B, f i = w (i:ℝ) from
    fun _ hh ↦ ite_eq_left (mem_range.mp hh))] at hs
  have hm : (∑ n ∈ range N, ∑ m ∈ range n, w (distance N m n)) ≤
      C*N*(((64*j : ℕ) : ℝ)*sampled w j K) := by
    refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (grouped hw j K) (by positivity)))
    apply sum_le_sum
    intro n hn
    apply sum_le_sum
    intro m _
    have hd := distance_nonneg N m n
    have hb : distance N m n ≤ ((32*N : ℕ) : ℝ) := distance_le.mpr
      ((Nat.sub_le _ _).trans ((oddPrime_strictMono (mem_range.mp hn)).le.trans hg))
    have hh : ⌊distance N m n/2⌋₊ < B := by
      apply (Nat.floor_lt (by positivity : 0 ≤ distance N m n/2)).mpr
      have he : B = 2*(32*N) := by unfold B N; ring
      rw [he]
      have hn' : 0 < N := Nat.mul_pos hj hk
      push_cast at hb ⊢
      linarith [show 0 < (N:ℝ) by positivity]
    unfold f
    rw [ite_eq_left hh]
    exact hw.1 (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hd
      ((Nat.floor_le (by positivity)).trans (half_le_self hd))
  refine (score_loss S x hw N).trans ?_
  have hn : 0 < N := Nat.mul_pos hj hk
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (div_nonneg loss_nonneg (Nat.cast_nonneg _))) (Nat.cast_nonneg _)).trans_eq
      (by change _ = _ / (depth N:ℝ) * sampled w j K; have := depth_pos N; field_simp)

end RokickiConstant.PrimeXor.Divergence

#print axioms RokickiConstant.PrimeXor.Divergence.sample_diverges
#print axioms RokickiConstant.PrimeXor.Divergence.error_bound
