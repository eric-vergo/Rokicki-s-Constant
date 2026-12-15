/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassEnergyTargets

/-! # Summing a moving window against arbitrary tests -/

open Finset
namespace RokickiConstant.PrimeClass

/-- Sum of rank weights over points of the shell falling inside a window. -/
noncomputable def rankWindow (p : ℕ → ℕ) (f : ℕ → ℝ) (n H x : ℕ) : ℝ :=
  ∑ k ∈ Ico n (2*n), if p k ∈ Ico x (x+H) then f k else 0

private theorem origins (H t N : ℕ) (hH : H ≤ t) (ht : t < N) (f : ℕ → ℝ) :
    ∑ x ∈ range N, (if t ∈ Ico x (x+H) then f x else 0) =
      ∑ i ∈ range H, f (t-i) := by
  rw [← sum_filter]
  refine sum_bij (fun x _ ↦ t-x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_range,mem_filter,mem_Ico] at hx ⊢
    omega
  · intro x hx y hy h
    simp only [mem_range,mem_filter,mem_Ico] at hx hy
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨t-i,?_,?_⟩
    · simp only [mem_range,mem_filter,mem_Ico]
      omega
    · omega
  · intro x hx
    rw [mem_filter,mem_Ico] at hx
    rw [Nat.sub_sub_self hx.2.1]

/-- The left endpoint hypothesis keeps all H origins in the summation range. -/
theorem rankWindow_pair {p : ℕ → ℕ} {n H : ℕ} (hp : StrictMono p) (hH : H ≤ p n)
    (f T : ℕ → ℝ) :
    ∑ x ∈ range (p (2*n)), rankWindow p f n H x * T x =
      ∑ i ∈ range H, ∑ k ∈ Ico n (2*n), f k * T (p k-i) := by
  simp only [rankWindow,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Ico] at hk
  exact origins H (p k) (p (2*n)) (hH.trans (hp.monotone hk.1)) (hp hk.2)
    (fun x ↦ f k * T x)

theorem rankWindow_sum {p : ℕ → ℕ} {n H : ℕ} (hp : StrictMono p) (hH : H ≤ p n)
    (f : ℕ → ℝ) :
    ∑ x ∈ range (p (2*n)), rankWindow p f n H x = H * ∑ k ∈ Ico n (2*n), f k := by
  simpa only [mul_one,sum_const,card_range,nsmul_eq_mul] using
    rankWindow_pair hp hH f (fun _ ↦ 1)

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.rankWindow_pair
