/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighVisible
import research.PrimeLagHighAverage
import research.PrimeLagTensorEvent

/-! # Separate the two multiplicity regimes with constants uniform in the pattern -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open PrimeTupleSelberg
variable {l m : ℕ}

theorem mult_pos {σ : Fin l → Fin m} (hσ : Function.Surjective σ) (i : Fin m) :
    0 < mult σ i := by
  obtain ⟨v,hv⟩ := hσ i
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩

theorem mult_sum (σ : Fin l → Fin m) : ∑ i, mult σ i = l := by
  simpa only [mult,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using sum_fiberwise_of_maps_to (s := univ) (g := σ) (t := univ)
    (fun _ _ ↦ mem_univ _) (fun _ ↦ (1:ℕ))

private theorem term_bound (t : Fin m → ℕ) (x : Fin m → ℕ) : |signedTerm t x| ≤ 1 := by
  rw [signedTerm,abs_prod]
  refine prod_le_one (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (turn_abs_le _)

private theorem absolute_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y H : ℕ, 2 ≤ y → 1 ≤ H →
      ∀ m : ℕ, ∀ σ : Fin l → Fin m, Function.Surjective σ →
        |multiplicitySum y H σ| ≤ C * (log y)^(l-m) * (H:ℝ)^m := by
  obtain ⟨A,hA,k,h⟩ := jointPointLaw_proof (l := l)
  choose D hd hb using fun m ↦ witnessLaw_proof m k
  let M := 1+∑ i ∈ range (l+1), D i
  have h₀ : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ (hd i).le)
  refine ⟨A*M,by positivity,fun y H hy hh m σ hσ ↦ ?_⟩
  have hm : m ≤ l := by simpa using Fintype.card_le_of_surjective σ hσ
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hM : D m ≤ M := le_add_of_nonneg_of_le zero_le_one
    (single_le_sum (fun i _ ↦ (hd i).le) (mem_range.mpr (Nat.lt_succ_of_le hm)))
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    ((hb m H hh).trans (mul_le_mul_of_nonneg_right hM (by positivity)))
    (by positivity : 0 ≤ A * (log y)^(l-m))).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  by_cases hi : Function.Injective x
  · rw [if_pos hi,if_pos hi,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (term_bound ..)).trans
      (h y hy m σ hσ x _ (prod_pos fun i _ ↦ witness_pos hx hi i)
        (fun _ _ ↦ visible_witness))
  simp [hi]

theorem multiplicityBound_proof (r : ℕ) : multiplicityBound r := by
  obtain ⟨A,hA,ha⟩ := absolute_bound (2*r)
  obtain ⟨C,hC,K,h⟩ := jointHeightLaw_proof (l := 2*r)
  let M := C*2^((2*r)^2)*6^r
  have hM : 0 < M := by unfold M; positivity
  refine ⟨A+M,by positivity,K,fun y H hy hh m σ hσ ↦ ?_⟩
  have hl : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hL : 0 ≤ log H := log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  split
  · refine (ha y H hy (by omega) m σ hσ).trans ?_
    gcongr
    exact le_add_of_nonneg_right hM.le
  let w (x : Fin m → ℕ) : ℝ := if Function.Injective x then signedTerm (mult σ) x else 0
  have h₁ (x) (hx : x ∈ assignments m H) (hw : w x ≠ 0) :
      Function.Injective x ∧ ∀ j, x j ∈ Ioc 0 H :=
    ⟨by by_contra hn; simp [w,hn] at hw, Fintype.mem_piFinset.mp hx⟩
  have h₂ := signedEventLaw_proof _ _ _ (zero_lt_two.trans_le hh) _ (mult_pos hσ)
    (mult_sum σ) (allPrimes y) all_prime
  have hm : m ≤ 2*r := by simpa using Fintype.card_le_of_surjective σ hσ
  have he : Fintype.card (Edge m) ≤ (2*r)^2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin,sq]
    exact Nat.mul_le_mul hm hm
  refine (h y hy m σ hσ H hh _ (assignments m H) w id h₁ _ (by positivity) h₂).trans ?_
  refine le_trans (b := M * (log y)^(2*r-m) * ((H:ℝ)^r * (log H)^K)) ?_ ?_
  · unfold M
    refine le_trans ?_ (le_of_eq (show C*(log y)^(2*r-m) *
      (2^((2*r)^2)*(6*(H:ℝ))^r)*(log H)^K = _ by rw [mul_pow]; ring))
    gcongr
    norm_num
  gcongr
  exact le_add_of_nonneg_left hA.le

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.multiplicityBound_proof
