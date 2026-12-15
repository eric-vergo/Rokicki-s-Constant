/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighMomentTargets
import research.PrimeLagLoss

/-! # Positive divisors for the pinned coordinates and pairwise collisions -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open PrimeTupleSelberg
variable {m H : ℕ} {x : Fin m → ℕ}

theorem witness_pos (hx : x ∈ assignments m H) (hi : Function.Injective x)
    (i : Fin m × Fin m) : 0 < witness x i := by
  unfold witness
  split
  · exact (mem_Ioc.mp (Fintype.mem_piFinset.mp hx _)).1
  rename_i h
  have hn := hi.ne h
  unfold Nat.dist
  omega

theorem visible_witness {p : ℕ} (h : visibleAt x p) : p ∣ witnessProd x := by
  rcases h with ⟨i,hi⟩|⟨i,j,hij,he⟩
  · refine dvd_trans ?_ (dvd_prod_of_mem (witness x) (mem_univ (i,i)))
    simpa [witness] using hi
  refine dvd_trans ?_ (dvd_prod_of_mem (witness x) (mem_univ (i,j)))
  simpa [witness,hij,dist_dvd] using he

private theorem loss_product {ι : Type} (S : Finset ι) (f : ι → ℕ) (hf : ∀ i, 0 < f i) :
    tripleLoss (∏ i ∈ S, f i) ≤ ∏ i ∈ S, tripleLoss (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [tripleLoss]
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (loss_mul (hf _) (prod_pos fun _ _ ↦ hf _)).trans
      (mul_le_mul_of_nonneg_left ih (loss_nonneg _))

theorem witness_dominate (hx : x ∈ assignments m H) (k : ℕ) :
    (if Function.Injective x then tripleLoss (witnessProd x)^k else 0) ≤
      1 + ∑ i, tripleLoss (witness x i)^(m*m*k) := by
  have hp (i : Fin m × Fin m) := pow_nonneg (loss_nonneg (witness x i)) (m*m*k)
  split
  · rename_i hi
    rcases isEmpty_or_nonempty (Fin m × Fin m) with h|h
    · simp [witnessProd,tripleLoss]
    obtain ⟨a,ha,hm⟩ := exists_max_image univ (fun i ↦ tripleLoss (witness x i)) univ_nonempty
    have hb := (loss_product univ (witness x) (witness_pos hx hi)).trans
      (prod_le_prod (fun _ _ ↦ loss_nonneg _) hm)
    rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin] at hb
    refine le_trans (pow_le_pow_left₀ (loss_nonneg _) hb k) ?_
    rw [← pow_mul]
    exact le_add_of_nonneg_of_le zero_le_one (single_le_sum (fun i _ ↦ hp i) ha)
  exact add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ hp _)

end RokickiConstant.MarkedMoments.Lag.Band.High
