/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighTargets

/-! # The generic contribution at an arbitrary order -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

variable {m p : ℕ}

noncomputable def g (p : ℕ) := 1/(p-1:ℝ)
noncomputable def base (p : ℕ) (I : Slots k) := g p ^ I.card
noncomputable def weight (p : ℕ) (I J : Slots k) :=
  (-1 - g p)^J.card * g p ^ (I \ J).card

def choices (I : Slots k) := I.powerset.erase ∅

theorem nonempty_choice {I J : Slots k} (h : J ∈ choices I) : J.Nonempty :=
  nonempty_iff_ne_empty.mpr (mem_erase.mp h).1

theorem expand_slots (p : ℕ) (I : Slots k) (σ : Fin k → Fin m)
    (P : Fin m → Prop) [DecidablePred P] :
    (∏ i ∈ I, if P (σ i) then (-1:ℝ) else g p) = base p I +
      ∑ J ∈ choices I, weight p I J * (if ∀ j ∈ J.image σ, P j then 1 else 0) := by
  have he (i : Fin k) : (if P (σ i) then (-1:ℝ) else g p) =
      (if P (σ i) then -1 - g p else 0) + g p := by split <;> ring
  simp_rw [he]
  rw [prod_add,← add_sum_erase _ _ (empty_mem_powerset I)]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun J _ ↦ ?_)
  · simp [base]
  rw [prod_ite_zero,prod_const,prod_const]
  simp only [forall_mem_image]
  unfold weight
  split <;> simp

noncomputable def generic (p : ℕ) (σ : Fin k → Fin m) (I : Slots k) :=
  base p I + ∑ J ∈ choices I, weight p I J * g p *
    (if (J.image σ).card = 1 then 1 else 0)

private theorem generic_image (σ : Fin k → Fin m) {J : Slots k} (h : J.Nonempty) :
    (if (J.image σ).card = 1 then (1:ℝ) else 0) =
      ∑ j, if ∀ k ∈ J.image σ, k = j then (1:ℝ) else 0 := by
  have hu := h.image σ
  have hh (j : Fin m) : (∀ k ∈ J.image σ, k = j) ↔ J.image σ = {j} := by
    constructor
    · intro hj
      obtain ⟨i,hi⟩ := hu
      exact Subset.antisymm (fun k hk ↦ mem_singleton.mpr (hj k hk))
        (singleton_subset_iff.mpr ((hj i hi) ▸ hi))
    · intro he; simp [he]
  simp_rw [hh]
  by_cases he : (J.image σ).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp he
    simp [hi]
  rw [if_neg he]
  exact (sum_eq_zero fun j _ ↦ if_neg (fun h ↦ he (card_eq_one.mpr ⟨j,h⟩))).symm

theorem generic_repr (p : ℕ) (σ : Fin k → Fin m) (I : Slots k) :
    generic p σ I = base p I + g p *
      ∑ j, ((∏ i ∈ I, if σ i = j then (-1:ℝ) else g p) - base p I) := by
  unfold generic
  congr 1
  simp_rw [fun j ↦ expand_slots p I σ (fun k ↦ k = j),add_sub_cancel_left]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun J hJ ↦ ?_
  rw [generic_image σ (nonempty_choice hJ),← mul_sum]
  ring

theorem generic_sum (hp : p.Prime) {σ : Fin k → Fin m} (hs : Function.Surjective σ) :
    ∑ I, generic p σ I = ((p:ℝ)/(p-1))^k * (1-(m:ℝ)/(p-1)) := by
  have h₀ (f : Fin k → ℝ) : (∑ I : Slots k, ∏ i ∈ I, f i) =
      ∏ i, (f i + 1) := by rw [prod_add_one,powerset_univ]
  have h₁ (j : Fin m) :
      (∑ I : Slots k, ∏ i ∈ I, if σ i = j then (-1:ℝ) else g p) = 0 := by
    rw [h₀]
    obtain ⟨i,hi⟩ := hs j
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  have h₂ : ∑ I : Slots k, base p I = ((p:ℝ)/(p-1))^k := by
    have hv : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    have hw : g p + 1 = (p:ℝ)/(p-1) := by unfold g; field_simp; ring
    simpa only [base,prod_const,hw,card_univ,Fintype.card_fin] using h₀ (fun _ ↦ g p)
  simp_rw [generic_repr]
  rw [sum_add_distrib,← mul_sum,sum_comm,h₂]
  have hj (j : Fin m) : (∑ I : Slots k, ((∏ i ∈ I, if σ i = j then (-1:ℝ) else g p) - base p I)) =
      0 - ((p:ℝ)/(p-1))^k := by rw [sum_sub_distrib,h₁,h₂]
  simp_rw [hj]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold g
  ring

end RokickiConstant.MarkedMoments.Lag.Band.High
