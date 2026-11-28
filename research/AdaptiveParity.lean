/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.AdaptivePredictionTargets

/-! # An exact dyadic count for arbitrary adaptive sign queries -/

open Finset
namespace RokickiConstant.PNT.AdaptivePrediction
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private theorem sign_cases (χ : G →* ℤ) (x : G) : χ x = 1 ∨ χ x = -1 := by
  exact Int.isUnit_iff.mp ((Group.isUnit x).map χ)

private theorem total_sign (χ : G →* ℤ) : ∃ z : ℤ, ∑ x, χ x = z*Fintype.card G := by
  classical
  by_cases h : ∀ x, χ x = 1
  · exact ⟨1,by simp [h]⟩
  · obtain ⟨a,ha⟩ := not_forall.mp h
    have ha' := (sign_cases χ a).resolve_left ha
    have H := Equiv.sum_comp (Equiv.mulLeft a) (fun x ↦ χ x)
    change ∑ x, χ (a*x) = ∑ x, χ x at H
    simp only [map_mul,ha',neg_one_mul,sum_neg_distrib] at H
    exact ⟨0,by linarith⟩

/-- The signed count of accepted inputs, after scaling by the depth denominator,
is an integral multiple of the group order. This allows repeated and dependent tests. -/
theorem integer_twistedAcceptance {Q : Type*} (query : Q → G →* ℤ) {n : ℕ} (t : Tree Q n)
    (χ : G →* ℤ) : ∃ z : ℤ, 2^n * ∑ x : G,
      (if t.run (fun q ↦ decide (query q x = 1)) then χ x else 0) = z*Fintype.card G := by
  classical
  induction t generalizing χ with
  | @leaf n answer =>
    cases answer with
    | false => exact ⟨0,by simp [Tree.run]⟩
    | true =>
      obtain ⟨z,hz⟩ := total_sign χ
      exact ⟨2^n*z,by simp [Tree.run,hz,mul_assoc]⟩
  | @query n q yes no hy hn =>
    let f (s : Tree Q n) (ψ : G →* ℤ) (x : G) : ℤ :=
      if s.run (fun r ↦ decide (query r x = 1)) then ψ x else 0
    obtain ⟨a,ha⟩ := hy χ
    obtain ⟨b,hb⟩ := hy (χ*query q)
    obtain ⟨c,hc⟩ := hn χ
    obtain ⟨d,hd⟩ := hn (χ*query q)
    refine ⟨a+b+c-d, ?_⟩
    have H (x : G) : 2*(if (Tree.query q yes no).run (fun r ↦ decide (query r x = 1))
        then χ x else 0) =
        f yes χ x + f yes (χ*query q) x + f no χ x - f no (χ*query q) x := by
      rcases sign_cases (query q) x with h | h <;>
        simp [Tree.run,f,h,MonoidHom.mul_apply] <;> split_ifs <;> ring
    have hs := Finset.sum_congr (s₁ := (univ : Finset G)) rfl (fun x _ ↦ H x)
    simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at hs
    dsimp [f] at hs
    simp only [MonoidHom.mul_apply] at hb hd
    rw [pow_succ,mul_assoc,hs,mul_sub,mul_add,mul_add,ha,hb,hc,hd]
    ring

end RokickiConstant.PNT.AdaptivePrediction
