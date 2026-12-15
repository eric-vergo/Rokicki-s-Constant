/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelPairs

/-! # Summation by parts for the physical mass of pairs -/

open Finset Filter Topology
namespace RokickiConstant.PrimeXor

private theorem layers {α : Type*} (A : Finset α) (b : α → ℕ) (D : ℝ)
    (hc : ∀ k : ℕ, (∑ a ∈ A, if b a < k then (1:ℝ) else 0) ≤ D*k)
    (K : ℕ) (f : ℕ → ℝ) (hf : Antitone f) (hn : ∀ i, 0 ≤ f i) :
    (∑ a ∈ A, if b a < K then f (b a) else 0) ≤ D * ∑ i ∈ range K, f i := by
  induction K generalizing f with
  | zero => simp
  | succ K ih =>
    let g i := max (f i - f K) 0
    have hg : Antitone g := fun _ _ h ↦ max_le_max (sub_le_sub (hf h) le_rfl) le_rfl
    have he (a) :
        (if b a < K+1 then f (b a) else 0) =
          (if b a < K then g (b a) else 0) + (if b a < K+1 then (1:ℝ) else 0) * f K := by
      by_cases h : b a < K
      · simp [h,Nat.lt_succ_of_lt h,g,max_eq_left (sub_nonneg.mpr (hf h.le))]
      by_cases h' : b a = K
      · simp [h']
      simp [h,show ¬ b a < K+1 by omega]
    have hsum : (∑ i ∈ range K, g i) = (∑ i ∈ range K, f i) - K*f K := by
      have h (i) (hi : i ∈ range K) : g i = f i - f K :=
        max_eq_left (sub_nonneg.mpr (hf (mem_range.mp hi).le))
      rw [sum_congr rfl h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [sum_congr rfl (fun a _ ↦ he a),sum_add_distrib,← sum_mul]
    refine (add_le_add (ih g hg (fun _ ↦ le_max_right _ _))
      (mul_le_mul_of_nonneg_right (hc _) (hn K))).trans_eq ?_
    rw [hsum,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem bucketLaw_proof : bucketLaw := by
  obtain ⟨C,hc,hu⟩ := cumulativePairLaw_proof
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hu] with N hN f hf hn hs
  let A := (range N).sigma (fun n ↦ range n)
  let b (a : Σ _ : ℕ, ℕ) := ⌊distance N a.2 a.1 / 2⌋₊
  have hb (k : ℕ) : (∑ a ∈ A, if b a < k then (1:ℝ) else 0) ≤ 2*C*N*k := by
    refine le_trans ?_ ((hN (2*k)).trans_eq (by push_cast; ring))
    rw [sum_sigma]
    apply sum_le_sum
    intro n _
    apply sum_le_sum
    intro m _
    by_cases h : b ⟨n,m⟩ < k
    · have hd : distance N m n / 2 < k :=
        (Nat.floor_lt (div_nonneg (distance_nonneg N m n) (by norm_num : (0:ℝ) ≤ 2))).mp h
      rw [ite_eq_left h,ite_eq_left (by push_cast; linarith)]
    rw [ite_eq_right h]
    split <;> norm_num
  let K := A.sup b + 1
  have hh := (layers A b (2*C*N) hb K f hf hn).trans
    (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range K) (fun i _ ↦ hn i)) (by positivity))
  have he (a) (ha : a ∈ A) : (if b a < K then f (b a) else 0) = f (b a) :=
    ite_eq_left (Nat.lt_succ_of_le (le_sup ha))
  rw [sum_congr rfl he,sum_sigma] at hh
  exact hh

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.bucketLaw_proof
