/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyFinite
import research.GapCoverDimension

/-! # Entropy lower bounds via the heavy bins of a shell -/

open Finset Filter Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem entropy_light {N : ℕ} (hn : 0 < N) (Y : ℕ → ℕ) {M ε : ℝ} (hm : 1 ≤ M)
    (hl : ∀ D : Finset ℕ, (D.card:ℝ) ≤ M →
      (((Ico N (2*N)).filter fun i ↦ Y i ∈ D).card:ℝ) ≤ ε*N) :
    (1-ε)*log M ≤ shellEntropy N Y := by
  let I := Ico N (2*N)
  let A := I.image Y
  let D := A.filter fun j ↦ (N:ℝ) ≤ M*shellFrequency N Y j
  have hd : (D.card:ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ) by positivity)
    have hx := sum_le_sum (s := D) (f := fun _ ↦ (N:ℝ))
      (g := fun j ↦ M*shellFrequency N Y j) fun _ he ↦ (mem_filter.mp he).2
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact (sum_le_sum_of_subset_of_nonneg (show D ⊆ A from filter_subset _ _)
      (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq (freq_sum N Y)
  let J := I.filter fun i ↦ Y i ∈ D
  have hj : (J.card:ℝ) ≤ ε*N := hl D hd
  have hj' : (1-ε)*N ≤ ((I \ J).card:ℝ) := by
    have hh : ((I \ J).card:ℝ) + J.card = N := by
      rw [← Nat.cast_add,card_sdiff_add_card_eq_card (show J ⊆ I from filter_subset _ _)]
      simp [I,show 2*N-N=N by omega]
    linarith
  unfold shellEntropy
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ)),
    freq_weight N Y (fun j ↦ log ((N:ℝ)/shellFrequency N Y j))]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hj' (log_nonneg hm)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    have hp : Y i ∈ A := mem_image_of_mem _ hi
    have hq : ¬(N:ℝ) ≤ M*shellFrequency N Y (Y i) :=
      fun hc ↦ hj (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨hp,hc⟩⟩)
    exact log_le_log (zero_lt_one.trans_le hm) ((le_div_iff₀ (freq_pos hp)).mpr (not_le.mp hq).le)
  · intro i hi _
    exact log_nonneg ((one_le_div (freq_pos (mem_image_of_mem Y hi))).mpr (freq_le N Y _))

theorem tail_entropy_lower {s ε : ℝ} (hs : s < 1) (hs' : 0 ≤ s) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℝ, 1 ≤ w →
      w/log N ≤ d → (1-ε)*s*log (log N/w) ≤
        shellEntropy N (fun i ↦ ⌊gapTail i/w⌋₊) := by
  obtain ⟨d,hd,ht⟩ := dimensionLaw_proof s hs ε he
  refine ⟨min 1 d,lt_min one_pos hd,?_⟩
  filter_upwards [ht,eventually_gt_atTop 1] with N hv hn w hw hm
  have hN : 0 < N := by omega
  have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hw' := zero_lt_one.trans_le hw
  have hx : 1 ≤ log N / w := (one_le_div hw').mpr
    ((div_le_one hL).mp (le_min_iff.mp hm).1)
  rw [mul_assoc,← log_rpow (by positivity : 0 < log N/w)]
  apply entropy_light hN _ (one_le_rpow hx hs')
  intro D hD
  let T := D.image fun j : ℕ ↦ (j:ℝ)*w
  have hT : (T.card:ℝ) ≤ (1/(w/log N))^s := by
    rw [one_div,inv_div]
    exact (Nat.cast_le.mpr card_image_le).trans hD
  have h := hv (w/log N) (by rwa [div_mul_cancel₀ _ hL.ne']) (le_min_iff.mp hm).2 T hT
  rw [div_mul_cancel₀ _ hL.ne'] at h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,_,mem_image_of_mem _ hj,abs_le.mpr ?_⟩
  have ha := (le_div_iff₀ hw').mp (Nat.floor_le (div_nonneg (gapTail_positive i).le hw'.le))
  have hb := (div_lt_iff₀ hw').mp (Nat.lt_floor_add_one (gapTail i/w))
  constructor <;> linarith

end RokickiConstant.GapCarry
