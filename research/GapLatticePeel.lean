/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeUnit

/-! # One backward step in the changing lattice -/

namespace RokickiConstant.GapModel
namespace Box.Lattice

variable {b c : ℕ} (P : Bases b c)

private lemma solve (h L : ℕ) (hl : P.valid L) (x y : ℤ) (hd : (P.pitch L:ℤ) ∣ y-x) :
    ∃ s t : ℤ, y-x = (c:ℤ)^L*t - (b:ℤ)^L*s ∧ (P.pitch h:ℤ) ∣ t-s := by
  have hv := P.cop_v (show 0 < L by obtain ⟨k,rfl⟩ := hl; omega)
  obtain ⟨a,d,had⟩ := ((hv.pow_right L).mul_right ((P.cop_g hl).pow_right h)).isCoprime
  obtain ⟨z,hz⟩ := hd
  have hb : (b:ℤ)^L = (P.g:ℤ)^L*P.u^L := by exact_mod_cast (congrArg (· ^ L) P.left).trans (mul_pow ..)
  have hc : (c:ℤ)^L = (P.g:ℤ)^L*P.v^L := by exact_mod_cast (congrArg (· ^ L) P.right).trans (mul_pow ..)
  refine ⟨a*z,a*z+(P.pitch h:ℤ)*(d*z),?_,d*z,by ring⟩
  rw [hz,hc,hb]
  unfold Bases.pitch
  push_cast [Nat.cast_sub P.uv.le] at had ⊢
  linear_combination - ((P.v:ℤ)-P.u)*P.g^L*z*had + a*z*P.g^L*P.geom_eq L

theorem peelLaw_proof : peelLaw := by
  intro b c P h L hl x y hd
  obtain ⟨s,t,he,hst⟩ := solve P h L hl x y hd
  obtain ⟨k,hk⟩ := hst
  let m : ℤ := P.period h L
  let w := x-(b:ℤ)^L*s
  let a := w/m
  have hm : 0 < m := by unfold m; exact_mod_cast P.period_pos h L
  have hr := Int.toNat_of_nonneg (Int.emod_nonneg w hm.ne')
  have hlt : (w%m).toNat < P.period h L := by
    have := Int.emod_lt_of_pos w hm
    unfold m at *
    omega
  have hm₁ : m = (b:ℤ)^L*P.v^L*P.g^h := by simp [m,Bases.period]
  have hm₂ : m = (c:ℤ)^L*P.u^L*P.g^h := by
    rw [hm₁,← mul_pow,← mul_pow]
    have h : b*P.v = c*P.u := by
      calc
        _ = P.g*P.u*P.v := congrArg (· * P.v) P.left
        _ = P.g*P.v*P.u := by ring
        _ = _ := congrArg (· * P.u) P.right.symm
    rw [show (b:ℤ)*P.v = (c:ℤ)*P.u by exact_mod_cast h]
  have hw : (w%m)+m*a = x-(b:ℤ)^L*s := Int.emod_add_mul_ediv w m
  refine ⟨⟨_,hlt⟩,s+(P.v:ℤ)^L*P.g^h*a,t+(P.u:ℤ)^L*P.g^h*a,?_,?_,?_⟩
  · rw [hr]
    rw [hm₁] at hw ⊢
    linear_combination -hw
  · rw [hr]
    rw [hm₂] at hw ⊢
    linear_combination he - hw
  · refine ⟨k-P.geom L*a,?_⟩
    unfold Bases.pitch at hk ⊢
    push_cast [Nat.cast_sub P.uv.le] at hk ⊢
    linear_combination hk + (P.g:ℤ)^h*a*P.geom_eq L

/-- First retry after a length-three block. The ordinary product alphabet is too small. -/
theorem retry_controls :
    8 ≤ 31 ∧ 31 < 2*2*2^3 ∧ (29:ℤ) = 31+2*(-1) ∧ (59:ℤ) = 31+4*7 ∧
    24 ≤ 95 ∧ 95 < 4*3*2^3 ∧ (91:ℤ) = 95+4*(-1) ∧ (137:ℤ) = 95+6*7 ∧
    (2:ℤ) ∣ 59-29 ∧ (2:ℤ) ∣ 137-91 ∧ (2:ℤ)^3 ∣ 7-(-1) := by decide

end Box.Lattice

end RokickiConstant.GapModel
