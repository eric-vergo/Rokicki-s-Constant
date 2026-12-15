/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketPairs

/-! # Uniform anti-concentration of moving intervals for the infinite prime tail -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem separate_visits (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, |gapTail i - t| ≤ δ * log N) →
      ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i < j → i+k < j) ∧
        (I.card:ℝ) ≤ J.card + ε*N := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1,one_pos,Eventually.of_forall fun N _ I _ _ ↦
      ⟨I,Subset.rfl,fun _ _ _ _ h ↦ h,?_⟩⟩
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have he : 0 < ε/2 := by positivity
    obtain ⟨c,hc,hu⟩ := ih he
    obtain ⟨d,hd,hv⟩ := thin_pairs (Nat.succ_pos k) he
    refine ⟨min c d,lt_min hc hd,?_⟩
    filter_upwards [hu,hv,eventually_gt_atTop 1] with N ha hb hn t I hi hy
    have hl : 0 < log N := log_pos (by exact_mod_cast hn)
    obtain ⟨J,hj,hs,hm⟩ := ha t I hi fun i h ↦
      (hy i h).trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl.le)
    have hp := hb t J (hj.trans hi) fun i h ↦
      (hy i (hj h)).trans (mul_le_mul_of_nonneg_right (min_le_right ..) hl.le)
    let T := J.filter fun i ↦ i+(k+1) ∉ J
    refine ⟨T,(filter_subset _ _).trans hj,?_,?_⟩
    · intro i h j h' hij
      have he := hs _ (mem_filter.mp h).1 _ (mem_filter.mp h').1 hij
      have hn : i+(k+1) ≠ j := fun e ↦ (mem_filter.mp h).2 (e.symm ▸ (mem_filter.mp h').1)
      omega
    · have ht : (J.card:ℝ) = (J.filter fun i ↦ i+(k+1) ∈ J).card + (T.card:ℝ) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := J) (p := fun i ↦ i+(k+1) ∈ J)).symm
      linarith

private theorem packing {J : Finset ℕ} {N k : ℕ} (hn : k ≤ N) (hj : J ⊆ Ico N (2*N))
    (hs : ∀ i ∈ J, ∀ j ∈ J, i < j → i+k < j) :
    J.card * (k+1) ≤ 3*N := by
  rw [← card_range (n := k+1), ← card_product, ← card_range (n := 3*N)]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ ↦ x.1+x.2)
  · rintro ⟨n,j⟩ h
    simp only [mem_coe,mem_product,mem_range] at h ⊢
    have := (mem_Ico.mp (hj h.1)).2
    omega
  · rintro ⟨n,j⟩ h ⟨m,l⟩ h' he
    simp only [mem_coe,mem_product,mem_range] at h h'
    change n+j = m+l at he
    rcases lt_trichotomy n m with hh | rfl | hh
    · have := hs _ h.1 _ h'.1 hh
      omega
    · simp [show j = l by omega]
    · have := hs _ h'.1 _ h.1 hh
      omega

theorem movingTailLaw_proof : movingTailLaw := by
  classical
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (6/ε)
  obtain ⟨δ,hd,hu⟩ := separate_visits k (by positivity : 0 < ε/2)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu,eventually_ge_atTop k] with N ha hn t
  let I := (Ico N (2*N)).filter fun i ↦ |gapTail i - t| ≤ δ*log N
  have hi : I ⊆ Ico N (2*N) := filter_subset _ _
  obtain ⟨J,hj,hs,hm⟩ := ha t I hi fun _ h ↦ (mem_filter.mp h).2
  have hp : (J.card:ℝ)*(k+1) ≤ 3*N := by exact_mod_cast packing hn (hj.trans hi) hs
  have hr : (J.card:ℝ) ≤ ε/2*N := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)+1)
    have hx := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le (Nat.cast_nonneg (α := ℝ) N)
    nlinarith only [hp,hx,show 0 ≤ ε*N by positivity]
  change (I.card:ℝ) ≤ _
  linarith

end RokickiConstant.GapCarry
