/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorLocalSigns
import research.PrimeXorGrid
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-! # A common fair source for the parity comparison and ordinary normality -/

open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace RokickiConstant.PrimeXor.LocalSigns
open GapWords DampedRace

theorem exists_fair :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : Ω → Stream,
      IsProbabilityMeasure μ ∧ Fair μ X := by
  let : MeasurableSpace Bit := ⊤
  let : MeasurableSingletonClass Bit := ⟨fun _ ↦ trivial⟩
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨Ω,m,μ,X,hm,hX,hi,hμ⟩ := exists_iid ℕ (bernoulliMeasure (0:Bit) 1 p)
  have hs : Measurable sign := measurable_of_countable _
  refine ⟨Ω,m,μ,fun ω i ↦ X i ω,hμ,fun i ↦ hs.comp (hm i),?_⟩
  intro I hI
  have hind := hi.precomp (show Function.Injective (fun i : I ↦ i.val) from Subtype.val_injective)
  have ht := hind.integral_fun_prod_comp (f := fun _ ↦ sign)
    (fun i ↦ (hm i.val).aemeasurable) (fun _ ↦ hs.aestronglyMeasurable)
  have hz (i : I) : ∫ ω, sign (X i.val ω) ∂μ = 0 := by
    change ∫ ω, (sign ∘ X i.val) ω ∂μ = 0
    rw [(hX i.val).integral_comp hs.aestronglyMeasurable,integral_bernoulliMeasure]
    norm_num [p,sign]
  simp_rw [hz] at ht
  rw [prod_const,card_univ,Fintype.card_coe,zero_pow (card_pos.mpr hI).ne'] at ht
  simp only [character,Nat.zero_add]
  simp_rw [← prod_coe_sort I (fun i ↦ sign (X i _))]
  exact ht

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Stream}

theorem Fair.blocks (h : Fair μ X) {s : ℕ} (hs : 0 < s) :
    ∀ᵐ ω ∂μ, blockNormal s (X ω) := by
  simp only [blockNormal,ae_all_iff]
  intro I hi
  let Y L n ω := if L = 0 then (0:ℝ) else character (X ω) I (s*n)
  have hu : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Y (depth N) n ω) / N)
      atTop (𝓝 0) := by
    apply Grid.rowLaw_proof μ Y 1 zero_le_one
    · intro L n
      by_cases hl : L = 0
      · simp [Y,hl,measurable_const]
      simpa only [Y,hl,ite_false] using h.character_measurable I (s*n)
    · intro L n ω
      unfold Y
      split
      · simp
      rw [abs_character,one_mul]
      exact_mod_cast Nat.pos_of_ne_zero ‹L ≠ 0›
    intro L m n hmn
    by_cases hl : L = 0
    · simp [Y,hl]
    have hne := shift_distinct hi (show s*m ≠ s*n from
      fun he ↦ (show m ≠ n by omega) (Nat.eq_of_mul_eq_mul_left hs he))
    refine Eq.trans ?_ (h.mean _ hne)
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Y,hl,ite_false]
    rw [← Nat.zero_add (s*m),← Nat.zero_add (s*n),character_shift,character_shift,character_mul,Nat.zero_add,Nat.zero_add]
  simpa only [Y,depth,Nat.succ_ne_zero,ite_false] using hu

theorem Fair.normal (h : Fair μ X) : ∀ᵐ ω ∂μ, Normal (X ω) := by
  filter_upwards [h.blocks (s := 1) (by decide)] with ω hh
  rw [normal_iff_bias]
  intro I hi
  unfold bias
  simpa only [one_mul] using hh I hi

end RokickiConstant.PrimeXor.LocalSigns

#print axioms RokickiConstant.PrimeXor.LocalSigns.exists_fair
#print axioms RokickiConstant.PrimeXor.LocalSigns.Fair.blocks
