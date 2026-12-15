/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCoverCount
import research.GapCoverPacking

/-! # Uniform sieve estimate for a prescribed set of return times -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem visits_shell (N : ℕ) (T : Finset ℝ) (r : ℝ) : tailCoverVisits N T r ⊆ Ico N (2*N) :=
  filter_subset _ _

theorem visits_mem {N i : ℕ} {T : Finset ℝ} {r : ℝ} (hi : i ∈ tailCoverVisits N T r) :
    ∃ t ∈ T, |gapTail i - t| ≤ r := (mem_filter.mp hi).2

theorem cover_returns {h k : ℕ} (hk : k ≤ h) {K R ε : ℝ}
    (hK : 0 < K) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ T : Finset ℝ,
      (T.card:ℝ)^(k+1) * (r+1)^k ≤ c * (log N)^k →
      ∀ J ∈ powersetCard k (univ : Finset (Fin h)), ∀ I ⊆ tailCoverVisits N T r,
      (∀ i ∈ I, primeOffset i h ≤ ⌊K*log N⌋₊) →
      (∀ i ∈ I, controlled h ⌊K*log N⌋₊ R i) →
      (∀ i ∈ I, ∀ j ∈ J, i+(j.val+1) ∈ tailCoverVisits N T r) →
      (I.card:ℝ) ≤ ε*N := by
  obtain ⟨C,hC,hc⟩ := controlled_tuple_count h
  have hr' := zero_lt_one.trans_le hR
  let A : ℝ := 2*(2^h+1)+1
  have ha : 0 < A := by unfold A; positivity
  let c := ε/(A^k*(K+1)^(h-k)*(C*R^((h+1)^2)))
  have hd : 0 < c := by unfold c; positivity
  refine ⟨c,hd,?_⟩
  filter_upwards [hc,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    1] with N hN hx r hr T ht J hj I hi hb he hp
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  have hH : (⌊K*log N⌋₊:ℝ) + 1 ≤ (K+1)*log N := by
    linarith [Nat.floor_le (mul_pos hK hx').le]
  have hn := cover_tuple_count J I T hr hb (fun i h ↦ visits_mem (hi h))
    (fun i h j hj ↦ visits_mem (hp i h j hj))
  rw [(mem_powersetCard.mp hj).2] at hn
  apply le_of_mul_le_mul_right _ (show 0 < log N ^ h by positivity)
  refine (hN _ R hR I (hi.trans (visits_shell ..)) hb he).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ C*N*R^((h+1)^2))).trans ?_
  have h₀ : (T.card:ℝ)*((T.card*(A*(r+1)))^k*((⌊K*log N⌋₊:ℝ)+1)^(h-k)) =
      (T.card:ℝ)^(k+1)*(r+1)^k*A^k*((⌊K*log N⌋₊:ℝ)+1)^(h-k) := by
    rw [mul_pow,mul_pow,pow_succ]; ring
  rw [h₀]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ A^k))
    (pow_le_pow_left₀ (by positivity) hH (h-k)) (by positivity) (by positivity))
    (by positivity : 0 ≤ C*N*R^((h+1)^2))).trans_eq ?_
  have hL : log N ^ h = log N ^ k * log N ^ (h-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [hL,mul_pow]
  unfold c
  field_simp

end RokickiConstant.GapCarry
