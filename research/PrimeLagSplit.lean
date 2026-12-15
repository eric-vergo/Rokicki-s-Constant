/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagAnchorTargets
import research.PrimeLagSixth

/-! # Split a physical test at an odd prime and keep every translate -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem weighted_sum_test (n H R : ℕ) :
    weightedSquare n H R =
      ∑ t ∈ range H, ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
        signedTest n H R (p+t)^2 := by
  let f := fun x ↦ signedTest n H R x ^ 2
  have h (x) : (window n H x).card * f x =
      ∑ i ∈ Ico n (2*n), if x ∈ Ico (oddPrime i) (oddPrime i + H) then f x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,window]
  change (∑ x ∈ range (oddPrime (2*n)+H), (window n H x).card * f x) = _
  simp_rw [h]
  rw [sum_comm]
  simp_rw [index_sum]
  rw [sum_comm (s:=range H)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hp := oddPrime_strictMono (mem_Ico.mp hi).2
  rw [← sum_filter,show (range (oddPrime (2*n) + H)).filter
    (fun x ↦ x ∈ Ico (oddPrime i) (oddPrime i + H)) = Ico (oddPrime i) (oddPrime i + H) by
      ext; simp only [mem_filter,mem_Ico,mem_range]; omega]
  rw [sum_Ico_eq_sum_range,show oddPrime i + H - oddPrime i = H by omega]

theorem lag_split_interval (p t l : ℕ) (hp : l ≤ p) (f : ℕ → ℝ) :
    ∑ i ∈ Ico (p-l) (p+t+1), f i =
      (∑ a ∈ Ioc 0 l, f (p-a)) + f p + ∑ a ∈ Ioc 0 t, f (p+a) := by
  have h₁ : ∑ a ∈ Ioc 0 l, f (p-a) = ∑ i ∈ Ico (p-l) p, f i := by
    refine sum_nbij (fun a ↦ p-a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha
      simp only [mem_Ioc] at ha
      exact mem_Ico.mpr (by omega)
    · intro a ha b hb he
      simp only [mem_coe,mem_Ioc] at ha hb
      dsimp only at he
      omega
    · intro i hi
      simp only [mem_coe,mem_Ico] at hi
      exact ⟨p-i,mem_Ioc.mpr (by omega),by dsimp only; omega⟩
  have h₂ : ∑ a ∈ Ioc 0 t, f (p+a) = ∑ i ∈ Ico (p+1) (p+t+1), f i := by
    refine sum_nbij (fun a ↦ p+a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha
      simp only [mem_Ioc] at ha
      exact mem_Ico.mpr (by omega)
    · intro a _ b _ he
      exact Nat.add_left_cancel he
    · intro i hi
      simp only [mem_coe,mem_Ico] at hi
      exact ⟨i-p,mem_Ioc.mpr (by omega),by dsimp only; omega⟩
  rw [h₁,h₂,← sum_Ico_consecutive f (by omega : p-l ≤ p+1) (by omega : p+1 ≤ p+t+1),
    sum_Ico_succ_top (by omega : p-l ≤ p)]

theorem turnIm_shift_plus {p : ℕ} (hp : p % 4 = 1 ∨ p % 4 = 3) (a : ℕ) :
    turnIm (p+a) = turnIm p * turnRe a := by
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold turnRe turnIm
  rw [Nat.add_mod]
  rcases hp with hp|hp <;> rw [hp] <;> interval_cases a % 4 <;> norm_num

theorem turnIm_shift_minus {p a : ℕ} (hp : p % 4 = 1 ∨ p % 4 = 3) (ha : a ≤ p) :
    turnIm (p-a) = turnIm p * turnRe a := by
  have h : p-a ≡ p+3*a [MOD 4] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [Nat.sub_add_cancel ha,show p+3*a+a=p+4*a by omega]
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 a)).symm.add_left p
  have he : turnRe (3*a) = turnRe a := by
    unfold turnRe
    split_ifs <;> first | omega | norm_num
  rw [← he,← turnIm_shift_plus hp]
  unfold turnIm
  rw [show (p-a)%4 = (p+3*a)%4 from h]

theorem split_test (n H R p t : ℕ) (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)))
    (hm : p % 4 = 1 ∨ p % 4 = 3) (ht : t < H) (hh : H ≤ oddPrime n) :
    let Y := oddPrime n
    let Z := oddPrime (2*n)
    let L := divisorTest R 1 Y Z (testScale Y Z)
    signedTest n H R (p+t) =
      turnIm p * (side n (H-t-1) R false p + L p + side n t R true p) := by
  intro Y Z L
  let l := H-t-1
  let f := fun i ↦ turnIm i * L i
  have hY : Y ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
  have hl : l ≤ p := (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (hh.trans hY))
  have hw : signedTest n H R (p+t) = ∑ i ∈ Ico (p-l) (p+t+1), f i := by
    change (∑ i ∈ range Z, if p+t ∈ Ico i (i+H) then f i else 0) = _
    rw [← sum_filter]
    refine sum_subset ?_ ?_
    · intro i hi
      have := mem_Ico.mp (mem_filter.mp hi).2
      exact mem_Ico.mpr (by unfold l; omega)
    · intro i hi hn
      have hu : Z ≤ i := by
        by_contra! hu
        have := mem_Ico.mp hi
        exact hn (mem_filter.mpr ⟨mem_range.mpr hu,mem_Ico.mpr (by unfold l at *; omega)⟩)
      simp [f,L,divisorTest,not_lt_of_ge hu]
  rw [hw,lag_split_interval _ _ _ hl,mul_add,mul_add]
  have h₁ : ∑ a ∈ Ioc 0 l, f (p-a) = turnIm p * side n (H-t-1) R false p := by
    unfold side
    dsimp only [offset]
    rw [mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    unfold f
    rw [turnIm_shift_minus hm ((mem_Ioc.mp ha).2.trans hl),mul_assoc]
    rfl
  have h₂ : ∑ a ∈ Ioc 0 t, f (p+a) = turnIm p * side n t R true p := by
    unfold side
    dsimp only [offset]
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    unfold f
    rw [turnIm_shift_plus hm,mul_assoc]
    rfl
  rw [h₁,h₂]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.split_test
