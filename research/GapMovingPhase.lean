/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapAdaptivePhaseTargets
import research.GapCollisionRefinement
import research.GapCollisionPeriod
import research.GapCollisionGain

/-! # A single phase test and the diagonal equivalent of the fixed family -/

open Filter Real
namespace RokickiConstant.GapCarry

theorem movingCollisionCriterion_proof : movingCollisionCriterion := by
  intro h
  apply phaseCollisionCriterion_proof
  intro t ht ε he
  obtain ⟨hp,_,hd⟩ := collisionPeriodLaw_proof
  refine ((h ε he).and_eventually ((hd t ht).and (eventually_ge_atTop 1))).mono ?_
  rintro N ⟨hu,hN,hn⟩
  exact (mul_le_mul_of_nonneg_left (collisionRefinement_proof N t _ ht (hp N) hN)
    (log_nonneg (by exact_mod_cast hn))).trans hu

theorem adaptivePhaseLaw_proof : adaptivePhaseLaw := by
  constructor
  · intro h
    have hs (k m : ℕ) : ∃ N : ℕ, m < N ∧ k.factorial ∣ collisionPeriod N ∧
        log N * phaseCollision N k.factorial ≤ 8/9 + 1/((k:ℝ)+1) := by
      have hh := h k.factorial k.factorial_pos (1/((k:ℝ)+1)) (by positivity)
      have hd := collisionPeriodLaw_proof.2.2 k.factorial k.factorial_pos
      obtain ⟨N,h₁,h₂,h₃⟩ := (hh.and_eventually ((eventually_gt_atTop m).and hd)).exists
      exact ⟨N,h₂,h₃,h₁⟩
    choose g hg using hs
    let F : ℕ → ℕ := Nat.rec (g 0 0) (fun k n ↦ g (k+1) n)
    refine ⟨F,strictMono_nat_of_lt_succ (fun k ↦ (hg (k+1) (F k)).1),?_⟩
    rintro (_|k)
    · exact (hg 0 0).2
    · exact (hg (k+1) (F k)).2
  · rintro ⟨F,hF,h⟩ t ht ε he
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    refine frequently_atTop.2 fun N ↦ ?_
    let k := m+t+N
    have hk : N ≤ F k := (show N ≤ k by unfold k; omega).trans (hF.id_le k)
    have hd := Nat.dvd_factorial ht (show t ≤ k by unfold k; omega)
    have hl : 1 ≤ (F k:ℝ) := by
      exact_mod_cast (show 1 ≤ F k from (show 1 ≤ k by unfold k; omega).trans (hF.id_le k))
    have hu := collisionRefinement_proof (F k) _ _ ht k.factorial_pos hd
    refine ⟨F k,hk,(mul_le_mul_of_nonneg_left hu (log_nonneg hl)).trans
      ((h k).2.trans (add_le_add le_rfl ?_))⟩
    rw [div_le_iff₀ (by positivity)]
    have hx : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by unfold k; omega)
    nlinarith [(div_lt_iff₀ he).mp hm]

end RokickiConstant.GapCarry
