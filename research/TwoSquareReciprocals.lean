/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import RokickiConstantPNT.DigitDensity

/-! # Reciprocal divergence for both odd residue classes from the prime digit mean -/

open Filter Topology Finset Real
namespace RokickiConstant.TwoSquare

private theorem weighted_lower {u w : ℕ → ℝ} {B : ℝ} (hu : ∀ n, 0 ≤ B + ∑ i ∈ range n, u i)
    (hw : Antitone w) (n : ℕ) :
    (B + ∑ i ∈ range n, u i) * w n ≤ B*w 0 + ∑ i ∈ range n, u i * w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (hw (Nat.le_succ n)) (hu (n+1))
    rw [Finset.sum_range_succ] at h
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith

private theorem selected (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (ht : Tendsto (fun n ↦ (∑ k ∈ range n, f k) / (n:ℝ)) atTop (𝓝 (1/2))) (M : ℝ) :
    ∃ n : ℕ, M < ∑ k ∈ range n, f k * (oddPrime k : ℝ)⁻¹ := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually
    (lt_mem_nhds (show (1:ℝ)/4 < 1/2 by norm_num)))
  have hu (n : ℕ) : 0 ≤ (B:ℝ) + ∑ i ∈ range n, (f i - 1/4) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rcases le_or_gt n B with h|h
    · have hn : (n:ℝ) ≤ B := by exact_mod_cast h
      linarith [sum_nonneg (s := range n) (fun i _ ↦ hf i),Nat.cast_nonneg (α := ℝ) n]
    have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hh : (1:ℝ)/4 < (∑ k ∈ range n, f k) / n := hB n h.le
    linarith [(lt_div_iff₀ hn).mp hh,Nat.cast_nonneg (α := ℝ) B]
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k ↦ by positivity)).mp not_summable_oddPrime_inv
  obtain ⟨n,hn⟩ := (hd.eventually_gt_atTop (4*(M+B*(oddPrime 0:ℝ)⁻¹))).exists
  have hw : Antitone (fun k ↦ (oddPrime k : ℝ)⁻¹) :=
    fun i j hij ↦ inv_anti₀ (by exact_mod_cast oddPrime_pos i)
      (by exact_mod_cast oddPrime_strictMono.monotone hij)
  have hh := (mul_nonneg (hu n) (show 0 ≤ (oddPrime n:ℝ)⁻¹ by positivity)).trans
    (weighted_lower hu hw n)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hh
  exact ⟨n,by linarith⟩

theorem class_recip (b : ℕ) (hb : b ≤ 1) (M : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 4 = 2*b+1) ∧ M < ∑ p ∈ T, (p:ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun i ↦ if rokickiDigit i = b then 1 else 0
  have ht : Tendsto (fun n ↦ (∑ k ∈ range n, f k) / (n:ℝ)) atTop (𝓝 (1/2)) := by
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
    · have he (i : ℕ) : f i = 1 - rokickiDigit i := by
        have := rokickiDigit_le_one i
        rcases show rokickiDigit i = 0 ∨ rokickiDigit i = 1 by omega with e|e <;> simp [f,e]
      have h := PNT.tendsto_rokickiDigit_mean.const_sub 1
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div]
      rw [div_self (by positivity : (n:ℝ) ≠ 0)]
    · have he (i : ℕ) : f i = rokickiDigit i := by
        have := rokickiDigit_le_one i
        rcases show rokickiDigit i = 0 ∨ rokickiDigit i = 1 by omega with e|e <;> simp [f,e]
      simp_rw [he]
      exact PNT.tendsto_rokickiDigit_mean
  obtain ⟨n,hn⟩ := selected f (fun i ↦ by unfold f; split <;> norm_num) ht M
  refine ⟨((range n).filter (fun i ↦ rokickiDigit i = b)).image oddPrime,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine ⟨prime_oddPrime i,?_⟩
    have hh := (mem_filter.mp hi).2
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
    · exact rokickiDigit_eq_zero_iff.mp hh
    · exact rokickiDigit_eq_one_iff.mp hh
  · rw [sum_image oddPrime_strictMono.injective.injOn,sum_filter]
    simpa [f,ite_mul] using hn

end RokickiConstant.TwoSquare
