/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPolynomialTargets

/-! # Every polynomial in the switched digits misses the baseline -/

open Filter Topology Real MvPolynomial
namespace RokickiConstant.SparseDeletion

theorem baseline_exclusion (h : gridEscape) {y : ℕ → ℝ} {q D : ℕ} (hq : 0 < q)
    (hg : ∀ k, ∃ z : ℤ, (q : ℝ) * 2 ^ (D * (pairSlot k + 1)) * y k = z)
    (ht : ∀ E : ℕ, Tendsto (fun k ↦ (2 : ℝ) ^ (E * (pairSlot k + 1)) *
      (y k - primeReading baseline)) atTop (𝓝 0)) : False := by
  let E := (D + 1) * 2 + 1
  have hl := (((finite_fast E).sub (ht E)).abs.const_mul ((q : ℝ)^2))
  rw [sub_zero, abs_zero, mul_zero] at hl
  let r := fun k ↦ (D+1) * (pairSlot k + 1)
  let n := fun k ↦ r k + (k + 1)
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by simp only [id]; unfold n; omega) tendsto_id
  obtain ⟨k, hk, he⟩ := ((hl.eventually (gt_mem_nhds zero_lt_one)).and
    (hn.eventually (h q hq))).exists
  obtain ⟨u, hu⟩ := finite_grid k
  obtain ⟨v, hv⟩ := hg k
  let m := pairSlot k + 1
  let a : ℤ := 2 ^ m * v - q * 2 ^ (D * m) * u
  let b := (q : ℝ) * 2 ^ n k
  have hb : 0 < b := by unfold b; positivity
  have ha : b * (rokickiConstant - a / b) =
      q * 2 ^ r k * (finiteValue k - y k) := by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne']
    unfold b a n
    push_cast
    rw [← hu, ← hv, pow_add, show r k = D * m + m by unfold r m; ring, pow_add]
    unfold m
    ring
  have hh : 1 < |b * (b * (rokickiConstant - a / b))| := by
    rw [← mul_assoc, ← sq, abs_mul, abs_of_pos (pow_pos hb _), mul_comm]
    exact (div_lt_iff₀ (pow_pos hb _)).mp (he a)
  rw [ha, abs_mul, abs_of_pos hb, abs_mul ((q : ℝ) * 2 ^ r k), abs_of_pos (by positivity)] at hh
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (by positivity)] at hk
  have hle : n k + r k ≤ E * (pairSlot k + 1) := by
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_succ
      (pairSlot_rapid.1.id_le k)) (r k)) (r k)).trans_eq ?_
    unfold E r
    rw [Nat.succ_eq_add_one]
    ring
  apply hk.not_ge
  refine hh.le.trans ?_
  unfold b
  rw [← mul_assoc, show (q : ℝ) * 2 ^ n k * (q * 2 ^ r k) =
    (q : ℝ)^2 * 2 ^ (n k + r k) by rw [pow_add]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hle) (abs_nonneg _)) (sq_nonneg _)

theorem deletionPolynomial_of_escape (h : gridEscape) : deletionPolynomialLaw := by
  unfold deletionPolynomialLaw
  simp_rw [selector_difference]
  rw [Algebra.adjoin_range_eq_range_aeval]
  rintro ⟨P, hp⟩
  let x := fun a ↦ binaryTail (switched a) 0
  let y := fun n a ↦ trunc (switched a) (pairSlot n)
  have hf : fastGrid x y (fun n ↦ pairSlot n + 1) :=
    ⟨fun n a ↦ trunc_grid (switched_bit a) _, fun a ↦ trunc_fast pairSlot_rapid
      (switched_bit a) (fun m hm ↦ by simp [switched, hm])⟩
  obtain ⟨q, hq, D, hg⟩ := clear_grid hf P
  refine baseline_exclusion h (y := fun n ↦ aeval (y n) P) hq hg ?_
  intro E
  exact hp ▸ fast_eval hf.2 E P

end RokickiConstant.SparseDeletion
