/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelPulse

/-! # The exact effect of a block on each weighted sum -/

open Finset Polynomial
namespace RokickiConstant.GapModel
namespace Channel

lemma width_ge (s : ℕ) : s+1 ≤ width s := Nat.le_self_pow (by decide : 2 ≠ 0) _

lemma response_sum (s b : ℕ) (u v : ℕ → ℕ) :
    (∑ i ∈ range (width s), ((pulse s u i:ℝ)-pulse s v i)*(b:ℝ)⁻¹ ^ i) =
      ∑ k ∈ range (s+1), response b k * ((clip s u (k+2):ℝ)-clip s v (k+2)) := by
  simp only [pulse,Nat.cast_sum,← sum_sub_distrib,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hd := (degree_le k).trans_lt ((mem_range.mp hk).trans_le (width_ge s))
  rw [response,eval₂_eq_sum_range' _ hd,sum_mul]
  apply sum_congr rfl
  intro i _
  have hc (w : ℕ → ℕ) : clip s w (k+2) ≤ radix s := min_le_right _ _
  rw [slope (hc u),slope (hc v),Int.coe_castRingHom]
  ring

lemma lower_rows {b s : ℕ} (u v : ℕ → ℕ) (h : 2 ≤ b)
    (he : ∀ k ≤ b, u k = v k) :
    (∑ i ∈ range (width s), ((pulse s u i:ℝ)-pulse s v i)*(b:ℝ)⁻¹ ^ i) = 0 := by
  rw [response_sum]
  apply sum_eq_zero
  intro k _
  rcases le_or_gt (k+2) b with hk|hk
  · simp [clip,he _ hk]
  simp [zero_earlier h hk]

lemma one_row {b s : ℕ} (u v : ℕ → ℕ)
    (he : ∀ k, k ≠ b+2 → u k = v k) :
    (∑ i ∈ range (width s), ((pulse s u i:ℝ)-pulse s v i)*((b+2:ℕ):ℝ)⁻¹ ^ i) =
    if b ≤ s then response (b+2) b * ((clip s u (b+2):ℝ)-clip s v (b+2)) else 0 := by
  rw [response_sum]
  have h (k : ℕ) (hk : k ≠ b) : clip s u (k+2) = clip s v (k+2) := by
    unfold clip
    rw [he _ (by omega)]
  split
  · rename_i hb
    rw [sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    intro k _ hk
    simp [h k hk]
  rename_i hb
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  simp [h k (by omega)]

end Channel

end RokickiConstant.GapModel
