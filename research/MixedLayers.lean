/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedLayerAxis

/-! # Lattice counting by determinant layers -/

open Finset
namespace RokickiConstant.MixedPower

private theorem cross_bound {d v : ℤ × ℤ} {k : ℕ} (hv : radius v ≤ k) :
    (cross d v).natAbs ≤ 2*k*radius d := by
  obtain ⟨h₁,h₂⟩ := radius_bounds hv
  obtain ⟨hd,he⟩ := radius_bounds (le_refl (radius d))
  have ha : (d.1*v.2).natAbs ≤ k*radius d := by
    rw [Int.natAbs_mul,mul_comm]
    exact Nat.mul_le_mul h₂ hd
  have hb : (v.1*d.2).natAbs ≤ k*radius d := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h₁ he
  rw [mul_assoc]
  unfold cross
  omega

private theorem parallel_of_zero {F : Finset (ℤ × ℤ)} {d : ℤ × ℤ}
    (hd : 0 < radius d) (hz : ∀ v ∈ F, cross d v = 0) : parallelVectors F := by
  intro v hv w hw
  have h₁ := hz v hv
  have h₂ := hz w hw
  unfold cross at *
  unfold radius at hd
  by_cases h : d.1 = 0
  · apply mul_left_cancel₀ (by omega : d.2 ≠ 0)
    linear_combination w.2 * (-h₁) + v.2 * h₂
  · apply mul_left_cancel₀ h
    linear_combination v.1 * h₂ - w.1 * h₁

private theorem layer_count {F : Finset (ℤ × ℤ)} {k P : ℕ} {d : ℤ × ℤ}
    (hd : 0 < radius d) (hp : 0 < P) (hk : ∀ v ∈ F, radius v ≤ k)
    (hmin : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → radius d ≤ radius (v-w))
    (hl : ∀ v ∈ F, (P:ℤ) ∣ cross d v) :
    F.card ≤ (2*(2*k*radius d)/P+1)*(2*k/radius d+1) := by
  rw [← card_range (_+1),← card_range (2*k/radius d+1),← card_product]
  apply card_le_card_of_injOn (fun v ↦
    (layerBin (2*k*radius d) P (cross d v),layerBin k (radius d) (mainCoord d v)))
  · intro v hv
    exact mem_product.mpr ⟨layerBin_mem (cross_bound (hk _ hv)),
      layerBin_mem (mainCoord_le d (hk _ hv))⟩
  · intro v hv w hw he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    refine axis_inj hd (hk _ hv) (hk _ hw) (hmin _ hv _ hw) ?_ h₂
    have hc := layerBin_close hp (cross_bound (hk _ hv)) (cross_bound (hk _ hw)) h₁
    have hdiv : P ∣ (cross d v - cross d w).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_sub (hl v hv) (hl w hw)))
    by_contra hne
    exact hc.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hdiv)

private theorem layer_product {k R P N : ℕ} (hr : 0 < R) (hrk : R ≤ 2*k)
    (hp : P ≤ 2*k*R) (hn : N ≤ (2*(2*k*R)/P+1)*(2*k/R+1)) :
    N*P ≤ 24*k^2 := by
  have h₁ : (2*(2*k*R)/P+1)*P ≤ 3*(2*k*R) := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*(2*k*R)) P
    omega
  have h₂ : (2*k/R+1)*R ≤ 4*k := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*k) R
    omega
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ ≤ (2*(2*k*R)/P+1)*(2*k/R+1)*P*R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ = (2*(2*k*R)/P+1)*P*((2*k/R+1)*R) := by ring
    _ ≤ 3*(2*k*R)*(4*k) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

/-- A finite set of signed vectors subject to determinant divisibility
and a lower bound on the distance between any two different vectors. -/
theorem layer_estimate {F : Finset (ℤ × ℤ)} {k P : ℕ}
    (hp : 0 < P) (hk : ∀ v ∈ F, radius v ≤ k)
    (hv : ∀ v ∈ F, ∀ w ∈ F, (P:ℤ) ∣ cross v w)
    (hs : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → P < 6^radius (v-w)) :
    layerEstimate k P F := by
  by_cases hn : 1 < F.card
  · obtain ⟨a,ha,b,hb,hne,hmin⟩ := shortest_vector hn
    let d := a-b
    have hd : 0 < radius d := radius_sub_pos hne
    have he (v : ℤ × ℤ) : cross d v = cross a v - cross b v := by
      simp only [cross,d,Prod.fst_sub,Prod.snd_sub]
      ring
    have hl : ∀ v ∈ F, (P:ℤ) ∣ cross d v := by
      intro v h
      rw [he]
      exact dvd_sub (hv _ ha _ h) (hv _ hb _ h)
    constructor
    · intro hnp
      have hp' : P ≤ 2*k*radius d := by
        by_contra! hh
        apply hnp
        apply parallel_of_zero hd
        intro v h
        by_contra hne
        have hdiv := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hl v h))
        exact hh.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv).trans (cross_bound (hk v h)))
      exact layer_product hd (radius_sub_le (hk a ha) (hk b hb)) hp'
        (layer_count hd hp hk hmin hl)
    · intro hpar _
      refine ⟨radius d,hd,hs a ha b hb hne,?_⟩
      have hc : F.card ≤ 2*k/radius d+1 := by
        rw [← card_range (2*k/radius d+1)]
        apply card_le_card_of_injOn (fun v ↦ layerBin k (radius d) (mainCoord d v))
        · intro v h
          exact layerBin_mem (mainCoord_le d (hk _ h))
        · intro v h w h' hh
          apply axis_inj hd (hk v h) (hk w h') (hmin v h w h') _ hh
          rw [he,he,hpar a ha v h,hpar b hb v h,hpar a ha w h',hpar b hb w h']
      exact (Nat.le_div_iff_mul_le hd).mp (by omega)
  · have hpar : parallelVectors F := by
      intro v hv w hw
      rw [card_le_one.mp (by omega : F.card ≤ 1) v hv w hw]
      simp [cross]
    exact ⟨fun h ↦ (h hpar).elim,fun _ h ↦ (hn h).elim⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.layer_estimate
