/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareParityTargets
import research.TwoSquareReciprocals

/-! # Upper bounds on doubling ratios contradict reciprocal divergence -/

open Finset Filter Topology Real
namespace RokickiConstant.TwoSquare
open scoped Classical
noncomputable section

def support (n : ℕ) := (range (n+1)).filter Nat.IsSumTwoSq

theorem mem_support {s n : ℕ} : s ∈ support n ↔ s ≤ n ∧ Nat.IsSumTwoSq s := by
  simp [support]

theorem card_support (n : ℕ) : (support n).card = Nat.sumTwoSqCount n := by
  rw [Nat.sumTwoSqCount,Nat.count_eq_card_filter_range]
  rfl

def B (n : ℕ) := (Nat.sumTwoSqCount n : ℝ)

def H (n : ℕ) := ∑ s ∈ support n, (s:ℝ)⁻¹

private theorem step (n : ℕ) (hn : 0 < n) : H (2*n) ≤ H n + B (2*n)/n := by
  have hs : support n ⊆ support (2*n) := by
    intro s hh
    obtain ⟨hl,hx⟩ := mem_support.mp hh
    exact mem_support.mpr ⟨by omega,hx⟩
  rw [H,H,← sum_sdiff hs,add_comm,div_eq_mul_inv]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _s ∈ support (2*n) \ support n, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro s hs
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
      have h : n ≤ s := le_of_not_ge fun hp ↦ hb (mem_support.mpr ⟨hp,(mem_support.mp ha).2⟩)
      exact inv_anti₀ (by positivity) (by exact_mod_cast h)
    _ ≤ B (2*n) * (n:ℝ)⁻¹ := by
      rw [sum_const,nsmul_eq_mul,B,← card_support]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)

private theorem dyadic_lower (M : ℝ) : ∃ k : ℕ, M < H (2^k) := by
  obtain ⟨T,ht,hm⟩ := class_recip 0 (by decide) M
  refine ⟨T.sup id,hm.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))⟩
  intro s hs
  obtain ⟨hp,hd⟩ := ht s hs
  apply mem_support.mpr
  exact ⟨le_trans (le_sup (f := id) hs) Nat.lt_two_pow_self.le, hp.isSumTwoSq (by omega)⟩

/-- Upper control on the count after doubling with slope below two is impossible. -/
theorem prohibit_slow {α C : ℝ} (hα : 1/2 < α) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, α * B (2*n) ≤ B n + C) : False := by
  let K := 2 / (2*α-1)
  have hden : 0 < 2*α-1 := by linarith
  have hk : 0 < K := by unfold K; positivity
  have he : K * (2*α-1) = 2 := div_mul_cancel₀ _ hden.ne'
  let V (n : ℕ) := H n + (K * B n + 2*K*C) / n
  have hv (n : ℕ) (hn : 0 < n) : V (2*n) ≤ V n := by
    have hn' : (0:ℝ) < n := by positivity
    have ha := step n hn
    unfold V
    push_cast
    refine (add_le_add_left ha _).trans ?_
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (h n) hk.le,
      congrArg (fun x ↦ x * B (2*n)) he]
  have hu (k : ℕ) : V (2^k) ≤ V 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ']; exact (hv _ (by positivity)).trans ih
  obtain ⟨k,hk'⟩ := dyadic_lower (V 1)
  exact hk'.not_ge ((le_add_of_nonneg_right (by unfold B; positivity :
    0 ≤ (K * B (2^k) + 2*K*C) / ((2^k:ℕ) : ℝ))).trans (hu k))

end
end RokickiConstant.TwoSquare
