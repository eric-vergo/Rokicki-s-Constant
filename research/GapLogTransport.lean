/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLogScale

/-! # Uniform shell budget for all depths up to a fixed multiple of log N in modulus -/

open Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem log_budget_uniform {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, (2:ℝ)^L ≤ K*log N →
      L ≤ N ∧ primeTail (2*N+L) - primeTail (N+L) ≤ (1+ε)*(N*log N) := by
  classical
  let P (N L : ℕ) := (2:ℝ)^L ≤ K*log N ∧
    ¬(L ≤ N ∧ primeTail (2*N+L) - primeTail (N+L) ≤ (1+ε)*(N*log N))
  let d (N : ℕ) := if h : ∃ L, P N L then h.choose else 0
  have hs : Tendsto (fun N ↦ (d N : ℝ) / N) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h
    filter_upwards [eventually_gt_atTop 1] with N hN
    change _ ≤ K * (log N / N)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold d
    split
    · rename_i he
      have ht : (he.choose:ℝ) ≤ 2^he.choose :=
        by exact_mod_cast (Nat.lt_two_pow_self (n := he.choose)).le
      exact ht.trans he.choose_spec.1
    · simp [mul_nonneg hK.le hx.le]
  filter_upwards [eventually_gt_atTop 1, hs.eventually (gt_mem_nhds zero_lt_one),
    (shellTailLaw_proof d hs).eventually (gt_mem_nhds
      (show 1 < 1+ε by linarith))] with N hN hd ht L hL
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hd' : d N ≤ N := by
    have h := (div_lt_iff₀ (by positivity)).mp hd
    rw [one_mul] at h
    exact_mod_cast h.le
  by_contra h
  have he : ∃ j, P N j := ⟨L,hL,h⟩
  have hp : P N (d N) := by simpa only [d, he, dite_true] using he.choose_spec
  exact hp.2 ⟨hd', ((div_lt_iff₀ (by positivity)).mp ht).le⟩

theorem log_success_of_switches {b : ℕ} (hb : 0 < b) {ζ : ℝ} (hζ : 0 < ζ)
    (hw : ∃ᶠ N : ℕ in atTop, ζ*N ≤ switches b N) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ L : ℕ,
      A * b * log N ≤ (2:ℝ)^L ∧ (2:ℝ)^L ≤ 2 * A * b * log N ∧
      (1+δ) * b * N * log N < residueSum b N L := by
  let A := 20/ζ
  have hA : 0 < A := by unfold A; positivity
  have hAζ : A*ζ = 20 := div_mul_cancel₀ _ hζ.ne'
  refine ⟨A,1,hA,zero_lt_one,?_⟩
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
    (show 0 < A*b by positivity)
  refine (hw.and_eventually ((ht.eventually_ge_atTop 1).and ((eventually_gt_atTop 1).and
    (log_budget_uniform (K := 2*A*b) (by positivity) zero_lt_one)))).mono ?_
  rintro N ⟨hW,hD,hN,hU⟩
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hD (by norm_num : (1:ℝ) < 2)
  have h₂ : (2:ℝ)^(j+1) ≤ 2*A*b*log N := by
    rw [pow_succ]
    change 2^j ≤ A*b*log N at hj
    linarith
  refine ⟨j+1,hj'.le,h₂,?_⟩
  have hu := mul_le_mul_of_nonneg_left (hU _ h₂).2 (Nat.cast_nonneg (α := ℝ) b)
  have hl := raw_switch_lower b N (j+1)
  rw [budget, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)] at hl
  have hs := mul_le_mul hW hj'.le (by positivity) (by positivity)
  change ζ*N*(A*b*log N) ≤ _ at hs
  linarith only [hs, hl, hu, congrArg (fun t : ℝ ↦ t*b*N*log N) hAζ,
    show 0 < (b:ℝ)*N*log N by positivity]

end RokickiConstant.GapCarry
