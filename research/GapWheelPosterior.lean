/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWheelPosteriorTargets
import research.GapWheelModel

/-! # The collision cost is uniform over posteriors on the current wheel state -/

open Finset
namespace RokickiConstant.GapCarry

theorem wheelMap_bijective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Function.Bijective (wheelMap hP) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_pi]; simp [wheelSize]⟩
  intro y
  let f (p : P) := p.val
  let v (p : P) := (y p).val
  have ht : ∀ i ∈ univ, f i ≠ 0 := fun p _ ↦ (hP _ p.property).1.ne_zero
  have hs : Set.Pairwise (↑(univ : Finset P) : Set P)
      (fun p q ↦ (f p).Coprime (f q)) := by
    intro p _ q _ hn
    have hp := (hP _ p.property).1
    have hq := (hP _ q.property).1
    exact hp.coprime_iff_not_dvd.mpr fun h ↦ hn (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  let n := Nat.chineseRemainderOfFinset v f univ ht hs
  refine ⟨⟨n.val,Nat.chineseRemainderOfFinset_lt_prod v f ht hs⟩,?_⟩
  funext p
  exact Fin.ext (Eq.trans (n.property p (mem_univ _)) (Nat.mod_eq_of_lt (y p).isLt))

private theorem mixture_sq {α : Type} [Fintype α] {π : α → ℝ} (f : α → ℝ)
    (hp : ∀ i, 0 ≤ π i) (hm : ∑ i, π i = 1) :
    (∑ i, π i*f i)^2 ≤ ∑ i, π i*(f i)^2 := by
  let m := ∑ i, π i*f i
  have hu i : π i * (2*m) * f i - π i * m^2 ≤ π i * (f i)^2 := by
    linarith only [mul_nonneg (hp i) (sq_nonneg (f i-m))]
  have h := sum_le_sum (s := univ) (fun i _ ↦ hu i)
  simp_rw [mul_right_comm (π _) (2*m),sum_sub_distrib,← sum_mul,hm] at h
  change m * (2*m) - 1*m^2 ≤ _ at h
  change m^2 ≤ _
  linarith

theorem posteriorLaw_proof : posteriorLaw := by
  intro P hP π hp hm w
  let Y (z : WheelState P) (a : Fin (wheelSize P)) :=
    ∏ p : P, unitPairWeight (z p) (wheelMap hP a p)
  have ht (z : WheelState P) :
      (∀ a, 0 ≤ Y z a) ∧ (∑ a, Y z a) = 1 ∧ wheelSize P * ∑ a, (Y z a)^2 ≤ (6/5:ℝ) := by
    obtain ⟨hn,he,hv⟩ := wheelTiltLaw_proof P hP z
    let e := Equiv.ofBijective _ (wheelMap_bijective hP)
    let F (y : WheelState P) := ∏ p : P, unitPairWeight (z p) (y p)
    refine ⟨fun a ↦ hn (e a),(e.sum_comp F).trans he,?_⟩
    change (wheelSize P:ℝ) * ∑ a, (F (e a))^2 ≤ _
    rw [e.sum_comp (fun y ↦ F y ^ 2),wheelSize,Nat.cast_prod]
    exact hv
  refine ⟨fun a ↦ sum_nonneg (fun z _ ↦ mul_nonneg (hp z) ((ht z).1 a)),?_,?_⟩
  · change ∑ a, ∑ z, π z*Y z a = _
    rw [sum_comm]
    simp_rw [← mul_sum,fun z ↦ (ht z).2.1,mul_one,hm]
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦
      mixture_sq (fun z ↦ Y z a) hp hm) (Nat.cast_nonneg _)).trans ?_
    rw [sum_comm,mul_sum]
    have hu (z : WheelState P) (_ : z ∈ univ) :
        wheelSize P * ∑ a, π z * (Y z a)^2 ≤ π z*(6/5) := by
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht z).2.2 (hp z)
    exact (sum_le_sum hu).trans_eq (by rw [← sum_mul,hm,one_mul])

theorem modelLiftLaw_proof : modelLiftLaw := by
  intro W hw p g z n B C _ _ hg _ hn hl hu hs
  have hW : W ≠ 0 := by rintro rfl; simp at hw
  let d := (W-(p+g)%W)+B
  let v := Nat.chineseRemainder (Nat.coprime_two_left.mpr hw) 0 d
  have hv : v.val < 2*W := Nat.chineseRemainder_lt_mul _ _ _ (by decide) hW
  have he : Even v.val := even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp v.property.1)
  let u := g + v.val
  have h₀ : p+u ≡ B [MOD W] := by
    unfold u
    rw [← add_assoc]
    refine (v.property.2.add_left (p+g)).trans ?_
    unfold d
    rw [← add_assoc]
    have hv' : p+g ≡ (p+g)%W [MOD W] := (Nat.mod_mod _ _).symm
    refine ((hv'.add_right _).add_right B).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hW)).le]
    simp [Nat.ModEq]
  let s := n-2*u
  have hu' : g ≤ u ∧ u < g+2*W := by unfold u; omega
  have h₁ : z ≤ s ∧ s ≤ z+12*W ∧ 2*u+s=n := by unfold s; omega
  refine ⟨u,s,hu'.1,hu'.2,h₁.1,h₁.2.1,hg.add he,by obtain ⟨r,hr⟩ := hn; exact ⟨r-u,by unfold s; omega⟩,h₁.2.2,h₀,?_⟩
  exact Nat.ModEq.add_left_cancel h₀ (by rw [show p+u+(p+u+s)=n+2*p by omega]; exact hs)

theorem modelValue_inj {W k b j c : ℕ} {a d : Fin W} (hb : b < 2) (hc : c < 2)
    (he : modelValue W k b a.val = modelValue W j c d.val) :
    k = j ∧ b = c ∧ a = d := by
  unfold modelValue at he
  have hh : k = j := by
    rcases lt_trichotomy k j with hk | hk | hk
    · have := Nat.mul_le_mul_right W (show k+2+1 ≤ j+2 by omega)
      rw [Nat.succ_mul] at this
      omega
    · exact hk
    · have := Nat.mul_le_mul_right W (show j+2+1 ≤ k+2 by omega)
      rw [Nat.succ_mul] at this
      omega
  subst j
  exact ⟨rfl,by omega,Fin.ext (by omega)⟩

theorem modelValue_window {W k b j : ℕ} (hj : j < W) (a : Fin W) :
    let n := 6+4*(k*W+j)+2*b
    n+4*W ≤ modelValue W k b a.val ∧ modelValue W k b a.val ≤ n+12*W := by
  unfold modelValue
  rw [add_mul]
  dsimp
  omega

end RokickiConstant.GapCarry
