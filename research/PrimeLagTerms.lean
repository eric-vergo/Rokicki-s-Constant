/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMajor
import research.RamanujanRace

/-! # Separating every diagonal and off-diagonal term -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

private theorem diag_core {t u v : ℕ} (ht : Squarefree t) (hu : Squarefree u)
    (hv : Squarefree v) (a : ℕ) :
    |unitTerm a a 0 t u v| ≤ (t:ℝ) * coef t^2 * (1 / ((u.lcm v).totient:ℝ)) *
      |atom u a| * |atom v a| := by
  have hp := Nat.pos_of_ne_zero ht.ne_zero
  have hn : (t.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
  unfold unitTerm
  rw [ramanujan_zero hp,abs_mul,abs_mul,abs_mul,abs_div (μ _ : ℝ),abs_mu (squarefree_lcm hu hv),
    Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)*t.totient/t.totient^3)]
  rw [show (t:ℝ) * (t.totient:ℝ) / t.totient^3 = t * (1 / (t.totient:ℝ))^2 by field_simp]
  gcongr
  exact inverse_phi ht

theorem diagonalTermLaw_proof : diagonalTermLaw := by
  intro t u v a ht hu hv
  obtain ⟨x,y,z,hg,rfl,rfl⟩ := gcd_parts u v
  have hz := (Nat.squarefree_mul_iff.mp hv).2.2.ne_zero.bot_lt
  have ht' := ht.ne_zero.bot_lt
  have h₀ := coef_nonneg x
  have h₁ := coef_nonneg y
  have h₂ := coef_nonneg z
  dsimp only
  rw [hg,Nat.mul_div_cancel _ hz,Nat.mul_div_cancel _ hz]
  refine (diag_core ht hu hv a).trans ?_
  refine (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (shared_inverse hu hv hg) (by positivity))
      (subfactor hu a) (abs_nonneg _) (by positivity))
    (subfactor hv a) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold coef gcdWeight
  field_simp

private theorem off_core {t u v a H : ℕ} (ht : Squarefree t) (hu : Squarefree u)
    (hv : Squarefree v) (ha : 0 < a) (hh : a ≤ H) :
    |∑ b ∈ (Ioc 0 H).erase a, turnRe b * unitTerm a b (Nat.dist a b) t u v| ≤
      5 * visible H t * visible H v * t * coef t^3 * (1 / ((u.lcm v).totient:ℝ)) *
        |atom u a| * coef v := by
  let K := (t:ℝ) / (t.totient:ℝ)^3 * ((μ (u.lcm v):ℝ) / (u.lcm v).totient) *
    atom u a * ((μ v:ℝ) / v.totient)
  have he (b : ℕ) :
      turnRe b * unitTerm a b (Nat.dist a b) t u v =
        turnRe b * ramanujan t (Nat.dist a b) * ramanujan v b * K := by
    unfold K unitTerm atom
    ring
  simp_rw [he]
  rw [← sum_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (ramanujan_turn ht hv ha hh) (abs_nonneg K)).trans ?_
  unfold K
  rw [abs_mul,abs_mul,abs_mul,abs_div,abs_div,abs_div,abs_mu hv,abs_mu (squarefree_lcm hu hv)]
  simp only [Nat.abs_cast,abs_pow]
  rw [show (t:ℝ) / (t.totient:ℝ)^3 = t * (1 / (t.totient:ℝ))^3 by ring]
  have ht' := visible_nonneg H t
  have hv' := visible_nonneg H v
  have hc := coef_nonneg t
  have hd := coef_nonneg v
  simp only [← mul_assoc]
  gcongr
  · exact inverse_phi ht
  exact inverse_phi hv

theorem offDiagonalTermLaw_proof : offDiagonalTermLaw := by
  intro t u v a H ht hu hv ha hh
  obtain ⟨x,y,z,hg,rfl,rfl⟩ := gcd_parts u v
  have hx := (Nat.squarefree_mul_iff.mp hu).2.1.ne_zero.bot_lt
  have hy := (Nat.squarefree_mul_iff.mp hv).2.1.ne_zero.bot_lt
  have hz := (Nat.squarefree_mul_iff.mp hv).2.2.ne_zero.bot_lt
  have ht' := ht.ne_zero.bot_lt
  have h₀ := coef_nonneg x
  have h₁ := coef_nonneg y
  have h₂ := coef_nonneg z
  have h₃ := coef_nonneg t
  have h₄ := visible_nonneg H t
  have h₅ := visible_nonneg H y
  have h₆ := loss_nonneg z
  dsimp only
  rw [hg,Nat.mul_div_cancel _ hz,Nat.mul_div_cancel _ hz]
  refine (off_core ht hu hv ha hh).trans ?_
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (visible_split hv H)
        (by positivity)) (by positivity)) (by positivity))
      (shared_inverse hu hv hg) (by positivity) (by positivity))
    (subfactor hu a) (abs_nonneg _) (by positivity))
    (coef_submul hy hz) (coef_nonneg _) (by positivity)).trans_eq ?_
  unfold coef visibleWeight gcdWeight
  field_simp
  ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.diagonalTermLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.offDiagonalTermLaw_proof
