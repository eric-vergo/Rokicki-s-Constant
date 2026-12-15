/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCyclePath

/-! # A boundary-corrected inequality for every binary block -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

private theorem finish_path {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) {b n D E g : ℕ}
    (he : 0 < E) {s : Finset ℕ} (hs : ∀ i ∈ s, b ≤ i)
    (hu : ∀ i ∈ s, ∀ j : ℕ, j < D+E → i+j*g < b+n)
    (r k l x : ℕ) (hr : k+l = r) (hx : x < D+E) (hm : x+k*D = l*E) :
    path w s (x*g) 0 r (k*hits w b n (D*g) + l*hits w b n (E*g)) := by
  induction r generalizing k l x with
  | zero =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst k l
    simp only [zero_mul,add_zero] at hm
    simpa only [hm,zero_mul,add_zero] using path.zero w s 0
  | succ r ih =>
    by_cases h : x < E
    · have hk : 0 < k := by
        by_contra! ht
        have hl : 1 ≤ l := by omega
        have h₁ := Nat.le_mul_of_pos_left E hl
        rw [show k = 0 by omega,zero_mul,add_zero] at hm
        omega
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.succ_mul] at hm ⊢
      have p : path w s (x*g) (x*g+D*g) 1 (hits w b n (D*g)) :=
        path.forward hw (fun i hi ↦ (hs i hi).trans (Nat.le_add_right ..)) (by
          intro i hi
          rw [add_assoc,← add_mul]
          exact hu i hi _ (by omega))
      have q := ih a l (x+D) (by omega) (by omega) (by omega)
      rw [add_mul] at q
      exact (p.trans q).shift rfl rfl (by omega) (by omega)
    have hl : 0 < l := by
      by_contra! ht
      rw [show l = 0 by omega,zero_mul] at hm
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [Nat.succ_mul] at hm ⊢
    have p : path w s ((x-E)*g) ((x-E)*g+E*g) 1 (hits w b n (E*g)) :=
      path.forward hw (fun i hi ↦ (hs i hi).trans (Nat.le_add_right ..)) (by
        intro i hi
        rw [add_assoc,← add_mul,Nat.sub_add_cancel (by omega : E ≤ x)]
        exact hu i hi x hx)
    rw [← add_mul,Nat.sub_add_cancel (by omega : E ≤ x)] at p
    have q := ih k a (x-E) (by omega) (by omega) (by omega)
    exact (p.reverse.trans q).shift rfl rfl (by omega) (by omega)

theorem reduced {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) (b n : ℕ) {D E g : ℕ}
    (hd : 0 < D) (he : 0 < E) (ho : Odd (D+E)) :
    n+g-(D*g+E*g) ≤ E*hits w b n (D*g) + D*hits w b n (E*g) := by
  let L := n+g-(D*g+E*g)
  let s := Ico b (b+L)
  have hs (i : ℕ) (hi : i ∈ s) : b ≤ i := (mem_Ico.mp hi).1
  have hu (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j < D+E) : i+j*g < b+n := by
    have h₁ := (mem_Ico.mp hi).2
    have h₂ := Nat.mul_le_mul_right g (show j+1 ≤ D+E from hj)
    rw [add_mul,one_mul,add_mul] at h₂
    have h₃ := hs i hi
    unfold L at h₁
    omega
  have h := finish_path hw he hs hu (D+E) E D 0 (by omega) (Nat.add_pos_left hd E)
    (by rw [zero_add,mul_comm])
  rw [zero_mul] at h
  simpa [s,L,Nat.card_Ico] using h.closed ho

theorem finiteLaw_proof : finiteLaw := by
  intro w hw b n d e hd he ho g
  have h₁ : d/g*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have h₂ : e/g*g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hd' : 0 < d/g := by
    by_contra! ht
    rw [show d/g = 0 from Nat.eq_zero_of_le_zero ht,zero_mul] at h₁
    omega
  have he' : 0 < e/g := by
    by_contra! ht
    rw [show e/g = 0 from Nat.eq_zero_of_le_zero ht,zero_mul] at h₂
    omega
  have h := reduced (g := g) hw b n hd' he' ho
  rw [h₁,h₂] at h
  refine (Nat.mul_le_mul_left g h).trans_eq ?_
  rw [mul_add,← mul_assoc,← mul_assoc g,mul_comm g (e/g),mul_comm g (d/g),h₁,h₂]

end RokickiConstant.MarkedMoments.Lag.Cycle
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.reduced
#print axioms RokickiConstant.MarkedMoments.Lag.Cycle.finiteLaw_proof
