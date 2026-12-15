/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighGeneric
import research.PrimeLagBandCount

/-! # Exact generic and exceptional coefficient expansion -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

variable {m p : ℕ}

noncomputable def labelWeight (s : Finset (Fin m)) (e : Label m) : ℝ :=
  (if e = none then if s.card = 1 then 1 else 0 else 0) +
    (if e = some (false,s) then 1 else 0) - (if e = some (true,s) then 1 else 0)

noncomputable def coeff (p : ℕ) (σ : Fin k → Fin m) (I : Slots k) (e : Label m) :=
  (if e = none then base p I else 0) +
    ∑ J ∈ choices I, weight p I J * g p * labelWeight (J.image σ) e

theorem coeff_generic (p : ℕ) (σ : Fin k → Fin m) (I : Slots k) :
    coeff p σ I none = generic p σ I := by simp [coeff,generic,labelWeight]

private theorem label_eval (p : ℕ) (s : Finset (Fin m)) (a : Fin m → ℕ) :
    ∑ e, labelWeight s e * hit p a e =
      (if s.card = 1 then 1 else 0) + hit p a (some (false,s)) - hit p a (some (true,s)) := by
  simp only [labelWeight,sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib]
  simp [hit]

theorem coeff_eval (hp : p.Prime) (σ : Fin k → Fin m) (a : Fin m → ℕ) (I : Slots k) :
    slotMean p σ a I = ∑ e, coeff p σ I e * hit p a e := by
  have hb (u : ℕ) :
      (∏ i ∈ I, localTerm p (u + a (σ i))) = base p I +
        ∑ J ∈ choices I, weight p I J *
          (if ∀ j ∈ J.image σ, p ∣ u + a j then 1 else 0) :=
    expand_slots p I σ (fun j ↦ p ∣ u + a j)
  have hd : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  unfold slotMean
  simp_rw [hb]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hp.one_le,Nat.cast_one,
    add_div,mul_div_cancel_left₀ _ hd,sum_comm]
  simp only [coeff,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_mul]
  rw [sum_ite_eq',if_pos (mem_univ _),show hit p a none = 1 from rfl,mul_one]
  congr 1
  rw [Finset.sum_div,sum_comm (s := (univ : Finset (Label m)))]
  refine sum_congr rfl fun J hJ ↦ ?_
  rw [← mul_sum,unit_slot_count ((nonempty_choice hJ).image σ) a hp]
  simp_rw [mul_assoc (weight p I J * g p)]
  rw [← mul_sum,label_eval]
  unfold g
  ring

end RokickiConstant.MarkedMoments.Lag.Band.High
