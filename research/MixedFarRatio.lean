/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedEdgeSystem
import research.MixedFarTargets

/-! # Reconstruction from an edge of greater precision -/

open Real
namespace RokickiConstant.MixedPower

private theorem far_multiplier_pos {u v : ℕ × ℕ} (hne : u ≠ v) (hle : u.1 ≤ v.1) :
    0 < 2^u.1 * cellMultiplier u.2 (v.1-u.1) v.2 := by
  apply Nat.mul_pos (by positivity)
  rcases hle.eq_or_lt with he|hlt
  · have hh : u.2 ≠ v.2 := fun h ↦ hne (Prod.ext he h)
    have hpow : (3:ℤ)^u.2 ≠ 3^v.2 := (pow_right_strictMono₀ (by decide : (1:ℤ) < 3)).injective.ne hh
    simpa [cellMultiplier,he,sub_eq_zero] using Int.natAbs_pos.mpr (sub_ne_zero.mpr hpow)
  · exact cellMultiplier_pos (Nat.sub_pos_of_lt hlt) _ _

private theorem far_multiplier {k n L : ℕ} {u v : ℕ × ℕ}
    (hk : 2 ≤ k) (hkL : k ≤ L) (hne : u ≠ v) (hle : u.1 ≤ v.1)
    (hu : u.1 ≤ k) (hu' : u.2 ≤ k) (hv : v.1 ≤ k) (hv' : v.2 ≤ k)
    (h : mixedEdge L n u v) :
    ∃ A : ℕ, 0 < A ∧ A ≤ 2^(4*k) ∧ edgeApprox L n A := by
  have hw (i j : ℕ) (hh : shiftHit i j (1/(2:ℝ)^(8*L))) :
      shiftHit i j (1/(2:ℝ)^(8*k)) := by
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))⟩
  have hsmall : mixedEdge k n u v := by
    obtain ⟨m,h₁,h₂⟩ := h
    exact ⟨m,⟨hu,hu',hw _ _ h₁.2.2⟩,hv,hv',hw _ _ h₂.2.2⟩
  exact ⟨_,far_multiplier_pos hne hle,(edge_approx (by omega) hsmall hle).1,
    (edge_approx (by omega) h hle).2⟩

/-- Retain the finer residual after reduction. Comparison with the denominator
for the wider tolerance needs only the weaker of the two estimates. -/
theorem far_ratio {k n L : ℕ} {u v : ℕ × ℕ}
    (hk : 2 ≤ k) (hkL : k ≤ L) (hne : u ≠ v)
    (hu : u.1 ≤ k) (hu' : u.2 ≤ k) (hv : v.1 ≤ k) (hv' : v.2 ≤ k)
    (h : mixedEdge L n u v) :
    ∃ (D : ℕ) (z : ℤ), 0 < D ∧ D ≤ 2^(4*k) ∧
      |(D:ℝ)*2^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*L) ∧ edgeSystem k n D := by
  have hex : ∃ A : ℕ, 0 < A ∧ A ≤ 2^(4*k) ∧ edgeApprox L n A := by
    rcases le_total u.1 v.1 with hle|hle
    · exact far_multiplier hk hkL hne hle hu hu' hv hv' h
    · exact far_multiplier hk hkL hne.symm hle hv hv' hu hu' (edge_symm h)
  obtain ⟨A,ha,hA,w,hw⟩ := hex
  have hw' := hw.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 5*k ≤ 5*L by omega)))
  obtain ⟨B,z,-,hb,-,hz,hs⟩ := edge_ratio (n := n) hk ha hA ⟨w,hw'⟩
  let y := Rat.divInt w A
  have hd : y.den ≤ A := Nat.le_of_dvd ha (Int.natCast_dvd_natCast.mp (Rat.den_dvd w A))
  rw [mul_assoc] at hw hw' hz
  have hdvd : y.den ∣ B := by
    refine shared_den_dvd (L := (2:ℝ)^(4*k)) ha (by exact_mod_cast hA)
      (by exact_mod_cast hb.trans hA) ?_ hw' hz
    rw [← pow_succ',mul_one_div,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine ⟨y.den,y.num,y.den_pos,hd.trans hA,?_,fun a b hh ↦ Nat.ModEq.of_dvd hdvd (hs _ _ hh)⟩
  rw [mul_assoc]
  exact reduced_ratio_error ha hw

end RokickiConstant.MixedPower
