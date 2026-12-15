/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSharedTargets
import research.MixedClusterRatio

/-! # Uniform rational reconstruction across ternary windows -/

open Real
namespace RokickiConstant.MixedPower

def edgeApprox (k n A : ℕ) : Prop :=
  ∃ z : ℤ, |(A:ℝ)*2^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k)

theorem edge_approx {k n : ℕ} {u v : ℕ × ℕ} (hk : 0 < k) (h : mixedEdge k n u v)
    (hle : u.1 ≤ v.1) :
    let A := 2^u.1 * cellMultiplier u.2 (v.1-u.1) v.2
    A ≤ 2^(4*k) ∧ edgeApprox k n A := by
  intro A
  obtain ⟨m,hu,hv⟩ := h
  have hu' : mixedCell k (n+u.1) m 0 u.2 := ⟨Nat.zero_le _,hu.2⟩
  have hv' : mixedCell k (n+u.1) m (v.1-u.1) v.2 := by
    refine ⟨(Nat.sub_le _ _).trans hv.1,hv.2.1,?_⟩
    rw [add_assoc, Nat.add_sub_of_le hle]
    exact hv.2.2
  obtain ⟨hh,z,hz⟩ := cell_approx hk hu' hv'
  constructor
  · rw [show 4*k = k+3*k by omega, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu.1) (by exact_mod_cast hh)
  · refine ⟨z,?_⟩
    dsimp [A]
    rw [pow_add] at hz
    push_cast
    convert hz using 4
    ring

theorem edge_symm {k n : ℕ} {u v : ℕ × ℕ} (h : mixedEdge k n u v) : mixedEdge k n v u :=
  let ⟨m,hu,hv⟩ := h
  ⟨m,hv,hu⟩

def edgeSystem (k n q : ℕ) : Prop :=
  ∀ u v : ℕ × ℕ, mixedEdge k n u v → 2^u.1 * 3^v.2 ≡ 2^v.1 * 3^u.2 [MOD q]

private theorem edge_congr {k n q : ℕ} {u v : ℕ × ℕ}
    (hk : 0 < k) (hs : ∀ B ≤ 2^(4*k), edgeApprox k n B → q ∣ B)
    (h : mixedEdge k n u v) (hle : u.1 ≤ v.1) :
    2^u.1 * 3^v.2 ≡ 2^v.1 * 3^u.2 [MOD q] := by
  obtain ⟨hb,he⟩ := edge_approx hk h hle
  have hd := Int.natCast_dvd_natCast.mpr (hs _ hb he)
  rw [Nat.modEq_iff_dvd]
  rw [Nat.cast_mul] at hd
  have hu : (q:ℤ) ∣ (2:ℤ)^u.1 * (2^(v.1-u.1) * 3^u.2 - 3^v.2) := by
    rw [cellMultiplier, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs,
      ← abs_of_nonneg (show (0:ℤ) ≤ 2^u.1 by positivity), ← abs_mul, dvd_abs] at hd
    exact hd
  rw [mul_sub,← mul_assoc, ← pow_add,Nat.add_sub_of_le hle] at hu
  push_cast
  exact hu

theorem edge_ratio {k n A : ℕ} (hk : 2 ≤ k) (ha : 0 < A) (hA : A ≤ 2^(4*k))
    (he : edgeApprox k n A) :
    ∃ (q : ℕ) (z : ℤ), 0 < q ∧ q ≤ A ∧ q.Coprime z.natAbs ∧
      |(q:ℝ)*2^n*rokickiConstant-z| ≤ 1/(2:ℝ)^(5*k) ∧ edgeSystem k n q := by
  obtain ⟨w,hw⟩ := he
  rw [mul_assoc] at hw
  let y := Rat.divInt w A
  have hd : y.den ≤ A := Nat.le_of_dvd ha (Int.natCast_dvd_natCast.mp (Rat.den_dvd w A))
  refine ⟨y.den,y.num,y.den_pos,hd,y.reduced.symm,?_,?_⟩
  · rw [mul_assoc]
    exact reduced_ratio_error ha hw
  have hs : ∀ B ≤ 2^(4*k), edgeApprox k n B → y.den ∣ B := by
    rintro B hb ⟨z,hz⟩
    rw [mul_assoc] at hz
    refine shared_den_dvd (L := (2:ℝ)^(4*k)) ha (by exact_mod_cast hA)
      (by exact_mod_cast hb) ?_ hw hz
    rw [← pow_succ',mul_one_div,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  intro u v h
  rcases le_total u.1 v.1 with hle|hle
  · exact edge_congr (by omega) hs h hle
  · exact (edge_congr (by omega) hs (edge_symm h) hle).symm

end RokickiConstant.MixedPower
