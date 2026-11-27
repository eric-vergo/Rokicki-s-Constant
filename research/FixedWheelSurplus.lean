/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWheelIdentity

/-! # A uniform separation from every fixed wheel -/

open Filter Topology
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

/-- A wheel survivor composite within `D` integers forces a uniform surplus of at least 2⁻ᴰ. -/
theorem surplus_of_nearby_composite {W n x D : ℕ} (hW : 0 < W) (hb : beyondFactors W n)
    (hx : Nat.nth Nat.Prime n < x) (hD : x ≤ Nat.nth Nat.Prime n + D)
    (hc : x.Coprime W) (hnp : ¬ x.Prime) :
    1 / (2 : ℝ) ^ D ≤ gapTail n - wheelValue W (Nat.nth Nat.Prime n) := by
  let k := Nat.count Nat.Prime x
  let j := k - n - 1
  have hnk : n < k := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 hx
  have he : n + j + 1 = k := by dsimp [j]; omega
  have hleft : Nat.nth Nat.Prime (n + j) < x :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 (by omega : n + j < k)
  have hright : x < Nat.nth Nat.Prime (n + j + 1) := by
    rw [he]
    exact lt_of_le_of_ne (Nat.le_nth_count Nat.infinite_setOfPred_prime _) fun h ↦ hnp (h ▸ Nat.prime_nth_prime k)
  have hj : j + 1 ≤ D := by
    have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat j n
    rw [Nat.add_comm j n] at hh
    change j + Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + j) at hh
    omega
  have hw : 1 ≤ skippedWeight W (n + j) := by
    apply (one_le_wheelValue hW hc).trans
    apply Finset.single_le_sum (f := wheelValue W)
    · exact fun y hy ↦ (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hleft, hright⟩, hc⟩
  have hs := skippedCompositeIdentity_proof W n hW hb
  calc
    _ ≤ 1 / (2 : ℝ) ^ (j + 1) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
    _ ≤ skippedWeight W (n + j) / 2 ^ (j + 1) := div_le_div_of_nonneg_right hw (by positivity)
    _ ≤ _ := by
      rw [← hs.tsum_eq]
      apply hs.summable.le_tsum j
      intro i _
      exact div_nonneg (Finset.sum_nonneg fun y hy ↦
        (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le) (by positivity)

/-- Any integer `a > 1` coprime to the wheel gives a fixed separation after reaching `a`. -/
theorem fixed_wheel_surplus {W n a : ℕ} (hW : 0 < W) (hb : beyondFactors W n)
    (ha : 1 < a) (hc : a.Coprime W) (hp : a ≤ Nat.nth Nat.Prime n) :
    1 / (2 : ℝ) ^ (a * W) ≤ gapTail n - wheelValue W (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  let D := a * W
  let t := (p - a) / D + 1
  let x := a * (1 + t * W)
  have hD : 0 < D := Nat.mul_pos (by omega) hW
  have he : x = a + D * t := by dsimp [x,D]; ring
  have hup := Nat.mul_div_le (p - a) D
  have hlow := Nat.lt_mul_div_succ (p - a) hD
  have hpx : p < x := by rw [he]; dsimp [t]; omega
  have hxp : x ≤ p + D := by
    rw [he]; dsimp [t]; rw [Nat.mul_add, Nat.mul_one]; omega
  apply surplus_of_nearby_composite hW hb hpx hxp
  · exact hc.mul_left (by simp [Nat.coprime_add_mul_right_left])
  · apply Nat.not_prime_mul ha.ne'
    have htw : 0 < t * W := Nat.mul_pos (Nat.succ_pos _) hW
    omega

/-- All sufficiently late starts whose fixed wheel value is at least six have a
positive separation from six. -/
theorem six_add_le_gapTail {W n : ℕ} (hW : 0 < W) (hb : beyondFactors W n)
    (hp : W + 1 ≤ Nat.nth Nat.Prime n) (h6 : 6 ≤ wheelValue W (Nat.nth Nat.Prime n)) :
    6 + 1 / (2 : ℝ) ^ ((W + 1) * W) ≤ gapTail n := by
  have h := fixed_wheel_surplus hW hb (show 1 < W + 1 by omega) (by simp) hp
  linarith

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.fixed_wheel_surplus
#print axioms RokickiConstant.GapWheelTargets.six_add_le_gapTail
