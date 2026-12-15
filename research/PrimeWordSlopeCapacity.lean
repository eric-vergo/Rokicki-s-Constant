/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopePeak

/-! # Exact thresholds at reciprocal slopes and their complements -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {a m b r P k t : ℕ}

theorem slopeFeasible.complement (h : slopeFeasible a m k t) (ham : a ≤ m) :
    slopeFeasible (m-a) m k t := by
  obtain ⟨z,x,y,u,v,⟨hx,hu,e,f,g,hp,hq⟩,hc⟩ := h
  let w : ℕ → Fin 2 := fun i ↦ 1 - z i
  let flip : Block k → Block k := fun B j ↦ 1 - B j
  have he (i : ℕ) : slopeWeight (m-a) m w i = -slopeWeight a m z i := by
    have eq : ((w i).val:ℤ) = 1 - (z i).val := by
      have hbit : ∀ d : Fin 2, (((1-d:Fin 2).val):ℤ) = 1 - d.val := by decide
      exact hbit _
    unfold slopeWeight
    rw [eq,Nat.cast_sub ham]
    ring
  have hl : visits w k u v x y ≤ visits z k x y u v := by
    unfold visits
    rw [union_comm (Icc u v)]
    have hwords : word w k = flip ∘ word z k := rfl
    rw [hwords, ← image_image]
    exact card_image_le
  refine ⟨w,u,v,x,y,⟨hu,hx,congrArg flip g,congrArg flip f.symm,congrArg flip e,?_,?_⟩,
    hl.trans hc⟩
  · simpa only [he,sum_neg_distrib,neg_pos] using hq
  · simpa only [he,sum_neg_distrib,neg_neg_iff_pos] using hp

/-- A sufficient congruence for equality at an arbitrary slope. The
two leg lengths b,r may be taken in either order. -/
theorem slopeCapacityOfProduct (ha : 0 < a) (ham : a < m) (hk : 0 < k)
    (hb : 0 < b) (hr : 0 < r) (hP : b ≤ P) (hmul : a*P+1 = m*b)
    (ht : t = b+r-1) (hc : cornerCount t = b*r) :
    slopeFeasible a m k t ↔ k+t ≤ m*cornerCount t := by
  refine ⟨fun h ↦ h.bound ha ham hk,fun h ↦ ?_⟩
  obtain ⟨z,_,_,hs⟩ := slopePeakLaw_proof a m b r P 2 ha ham hb hr hP hmul le_rfl
  rw [hc,← mul_assoc,ht] at h
  rw [ht]
  exact ⟨z,_,_,_,_,hs k hk h⟩

theorem reciprocalThreshold (hm : 2 ≤ m) (hk : 0 < k) :
    slopeFeasible 1 m k t ↔ k+t ≤ m*cornerCount t := by
  by_cases ht : t = 0
  · refine ⟨fun h ↦ h.bound (by decide) hm hk,fun h ↦ ?_⟩
    rw [ht,show cornerCount 0 = 0 by decide,mul_zero] at h
    omega
  let b := t/2+1
  let r := (t+1)/2
  have h : 2*b ≤ m*b := Nat.mul_le_mul_right _ hm
  have hb : 0 < b := Nat.succ_pos _
  exact slopeCapacityOfProduct (P := m*b-1) (by decide) hm hk hb
    (show 0 < r by unfold r; omega) (by omega) (by rw [one_mul]; omega)
    (by unfold b r; omega) (cornerCount_mul t)

theorem reciprocalCapacityLaw_proof : reciprocalCapacityLaw := by
  intro a m k t hm ha hk
  rcases ha with rfl|ha
  · exact reciprocalThreshold hm hk
  refine ⟨fun h ↦ h.bound (by omega) (by omega) hk,fun h ↦ ?_⟩
  rw [show a = m-1 by omega]
  exact ((reciprocalThreshold hm hk).mpr h).complement (by omega)

/-- At denominator two the integer capacity is the original sharp condition. -/
theorem halfThreshold (hk : 0 < k) :
    slopeFeasible 1 2 k t ↔ 2*k ≤ t^2+1 := by
  rw [reciprocalThreshold le_rfl hk,cornerCount_mul]
  let u := t/2
  rcases (show t = 2*u ∨ t = 2*u+1 by unfold u; omega) with h|h
  · rw [show (t+1)/2 = u by omega]
    change k+t ≤ 2*((u+1)*u) ↔ _
    rw [h]
    constructor <;> intro h' <;> nlinarith
  · rw [show (t+1)/2 = u+1 by omega]
    change k+t ≤ 2*((u+1)*(u+1)) ↔ _
    rw [h]
    constructor <;> intro h' <;> nlinarith

end RokickiConstant.MarkedMoments.Lag.Words.Loops

open RokickiConstant.MarkedMoments.Lag.Words.Loops
#print axioms slopeCapacityOfProduct
#print axioms reciprocalCapacityLaw_proof
#print axioms halfThreshold
