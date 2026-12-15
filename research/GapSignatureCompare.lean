/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSignatureCollision

/-! # Low conditional collision forces a high minimum rank -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- Triangular comparison for any decodable zero-based rank assignment. -/
theorem past_collision_rank {N L : ℕ} (hn : 0 < N) {x : ℝ} (hx : 0 < x)
    {f : ℕ → ℕ} (hf : pastCode N L f) :
    16*x*N - 16*(∑ i ∈ Ico N (2*N), (f i:ℝ)) - 16*N ≤
      9*x^2*N*pastCollision N L := by
  let t := collisionPeriod N
  have ht : 0 < t := collisionPeriodLaw_proof.1 N
  let I := Ico N (2*N)
  let J (r) := I.filter fun i ↦ i%t = r
  let Y (i) := 2*f i
  let w (i) := shiftedTent x 0 (Y i/2)
  have hc : I.card = N := by rw [Nat.card_Ico]; omega
  have hm : Set.MapsTo (fun i ↦ i%t) I (range t) :=
    fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ ht)
  have hy : pastCode N L Y := by
    intro i hi j hj he heq
    exact hf i hi j hj he (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq)
  have ha (r : ℕ) (_ : r ∈ range t) :
      8*(∑ i ∈ J r, w i) ≤ 9*x^2*classCollision (J r) (pastLabel L) + (16+8*x)*(J r).card := by
    refine (collision_class_bound (J r) Y ?_ 0 hx).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pastCode_collision hy r) (by positivity)) le_rfl)
    intro i _ j _
    simp [Y]
  have hs := sum_le_sum ha
  have hJ : ∑ r ∈ range t, ((J r).card:ℝ) = N := by
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise hm,hc]
  have hw : ∑ r ∈ range t, ∑ i ∈ J r, w i = ∑ i ∈ I, w i :=
    sum_fiberwise_of_maps_to hm w
  have ht' : ∑ r ∈ range t, classCollision (J r) (pastLabel L) = N*pastCollision N L := by
    unfold pastCollision
    dsimp only
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [← mul_sum,hw,sum_add_distrib,← mul_sum,← mul_sum,hJ,ht'] at hs
  have he : ∑ i ∈ I, (3*x - 2*(f i:ℝ)) ≤ ∑ i ∈ I, w i := by
    refine sum_le_sum fun i _ ↦ ?_
    simp only [w,shiftedTent,Nat.zero_le,ite_true,Nat.sub_zero,Y,Nat.mul_div_cancel_left
      _ (by decide : 0 < 2)]
    exact le_max_left _ _
  rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul,← mul_sum] at he
  unfold I at he hs
  linarith

/-- Thus the rank hypothesis suffices whenever the collision hypothesis does. -/
theorem pastRank_of_collision (h : pastCollisionInput) : pastRankInput := by
  intro ε he
  have hx := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop he
  refine ((h ε he).and_eventually ((hx.eventually_ge_atTop 4).and
    (eventually_gt_atTop 1))).mono ?_
  rintro N ⟨⟨L,hL,hu⟩,ha,hn⟩
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  refine ⟨L,hL,fun f hf ↦ ?_⟩
  change 4 ≤ ε * log N at ha
  linarith only [past_collision_rank (show 0 < N by omega) hl hf,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ 9 * log N * N by positivity),
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) N),
    Nat.cast_nonneg (α := ℝ) N]

end RokickiConstant.GapCarry
