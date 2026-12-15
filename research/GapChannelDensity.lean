/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelPlacement

/-! # Only a vanishing fraction of slots is used -/

open Finset Filter Real
namespace RokickiConstant.GapModel
namespace Channel.Frame

variable {M N : ℕ} (F : Frame M N) (d : Code)

noncomputable def spots (n : ℕ) := (range n).filter fun i ↦ F.extra d i ≠ 0

lemma added (j : ℕ) : (F.spots d (F.edge (j+1))).card ≤
    (F.spots d (F.edge j)).card + (F.stage j+1) := by
  let J := Ico (F.edge j) (F.edge j+(F.stage j+1))
  have hh : F.spots d (F.edge (j+1)) ⊆ F.spots d (F.edge j) ∪ J := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    rcases lt_or_ge i (F.edge j) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,he⟩)
    apply mem_union_right
    refine mem_Ico.mpr ⟨h,?_⟩
    by_contra! hn
    have hu := mem_range.mp hi
    rw [F.ends] at hu
    have hx := F.extra_at d (j := j) (i := i-F.edge j) (by omega)
    rw [Nat.add_sub_of_le h,pulse_zero (by omega),mul_zero] at hx
    exact he hx
  refine (card_le_card hh).trans ((card_union_le ..).trans ?_)
  simp [J]

lemma growth {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop,
      ((F.spots d (F.edge j)).card:ℝ) ≤ C + δ*F.edge j := by
  have ht : Tendsto (fun j ↦ (F.stage j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.grows
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (1/δ))
  refine ⟨(F.spots d (F.edge k)).card,eventually_atTop.mpr ⟨k,?_⟩⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ j hj ih =>
    have hl : (1:ℝ) ≤ δ*(F.stage j+1) := by
      have := (div_le_iff₀ hδ).mp (hk j hj)
      linarith
    have hw := mul_le_mul_of_nonneg_right hl
      (by positivity : (0:ℝ) ≤ F.stage j+1)
    refine (Nat.cast_le (α := ℝ) |>.mpr (F.added d j)).trans ?_
    rw [F.ends,width]
    push_cast
    linarith

lemma sparse {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((F.spots d (2*n)).card:ℝ) ≤ ε*n := by
  obtain ⟨C,hC⟩ := F.growth d (show 0 < ε/5 by positivity)
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2*n; omega) tendsto_id
  have hj : Tendsto (fun n : ℕ ↦ F.index (2*n)+1) atTop atTop :=
    tendsto_add_atTop_nat 1 |>.comp (F.index_grows.comp ht)
  filter_upwards [ht.eventually_ge_atTop F.start,hj.eventually hC,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (5*C/ε)]
    with n hn hc he'
  let j := F.index (2*n)
  have h₁ : (F.spots d (2*n)).card ≤ (F.spots d (F.edge (j+1))).card :=
    card_le_card (filter_subset_filter _ (range_mono (F.index_lt _).le))
  have h₂ : (F.edge (j+1):ℝ) ≤ 4*n := by
    exact_mod_cast (show F.edge (j+1) ≤ 4*n by
      have : F.edge j ≤ 2*n := F.index_le hn
      have := F.span_limit j
      omega)
  refine (Nat.cast_le.mpr h₁).trans (hc.trans ?_)
  change C+ε/5*F.edge (j+1) ≤ ε*n
  linarith [(div_le_iff₀ he).mp he',mul_le_mul_of_nonneg_left h₂ he.le]

lemma base_sparse {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (edits F.R.W.base primes n:ℝ) ≤ ε*n := by
  have h : Box.spaced 3 F.R.W.cap F.R.W.base := by
    intro i _ hi hn
    have hp : 0 < i := by
      by_contra! h
      exact hi ((F.R.W.active i).early _ (h.trans (Nat.zero_le _)))
    have hs := (F.R.W.active i).sparse (i-1) (by rw [Nat.sub_add_cancel hp]; exact hi)
    exact (hn (Or.inl (hs.trans (Nat.le_add_right ..)))).elim
  let t := log (3:ℕ) + 1
  have ht : 0 < t := by unfold t; positivity
  have hr := Box.rate F.R.big F.R.W.tiny h (c := t) (by unfold t; linarith)
  filter_upwards [hr,loglog_grows.eventually_ge_atTop (t/ε)] with n hn hg
  apply le_of_mul_le_mul_right _ ht
  have := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hg)
    (Nat.cast_nonneg (α := ℝ) (edits F.R.W.base primes n))
  linarith [mul_le_mul_of_nonneg_right hn he.le]

lemma density {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (edits (F.seq d) primes n:ℝ) ≤ ε*n := by
  have h : 0 < ε/2 := by positivity
  filter_upwards [F.base_sparse h,F.sparse d h] with n hb hs
  let J := (Ico n (2*n)).filter fun i ↦ F.R.W.base i ≠ primes i
  have hu : edits (F.seq d) primes n ≤ (J ∪ F.spots d (2*n)).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    by_cases hh : F.R.W.base i = primes i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,
        fun he ↦ hne (by rw [seq,hh,he,add_zero])⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,hh⟩)
  refine (Nat.cast_le.mpr (hu.trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  change (J.card:ℝ) ≤ _ at hb
  linarith

lemma outputs (F : Frame (4*M) (N+1)) (d : Code) : admissible M N (F.seq d) := by
  have hf (i) : F.seq d i ≡ primes i [MOD 4] := (F.aligned d i).of_dvd (dvd_mul_right ..)
  refine ⟨F.strict d,fun i hi ↦ F.early d ((Nat.lt_succ_of_le hi).trans_le
    (F.R.W.stage 0).plan.late),F.below d,fun i ↦ (F.aligned d i).of_dvd (dvd_mul_left ..),
    hf,reading_eq hf,F.stable d,?_,negligible_of_tiny F.R.W.tiny_three
      (fun i ↦ ⟨F.below d i,F.above_prime d i⟩),fun _ h ↦ F.density d h,
    fun _ hb ↦ F.summable d hb⟩
  intro ε hε
  filter_upwards [F.R.W.tiny_three ε hε,loglog_grows.eventually_ge_atTop 0] with i hi hl
  refine (mul_le_mul_of_nonneg_right ?_ hl).trans hi
  rw [sub_le_iff_le_add,add_comm _ (primes i:ℝ)]
  exact_mod_cast F.above_prime d i

end Channel.Frame

end RokickiConstant.GapModel
