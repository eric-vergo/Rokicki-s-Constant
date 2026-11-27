/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseGridCoverageTargets

/-! # An exact base-four certificate for the first surviving odd coefficient coprime to 15 -/

namespace RokickiConstant.CrossBase

private def separates (m a : ℕ) : Bool :=
  (List.range 12).any fun j ↦ decide (m < (4 ^ j * a % m) * 3)

private def passesCheck (m : ℕ) : Bool :=
  m % 2 == 0 || m % 3 == 0 || m % 5 == 0 ||
    (List.range (m / 3)).all fun t ↦ separates m (t + 1)

set_option maxRecDepth 10000 in
-- The kernel evaluates at most twelve residues per initial numerator below the cutoff.
private theorem checked : (List.range 341).all passesCheck = true := by decide

private theorem orbit_341 (j : ℕ) :
    let r := (4 ^ j * 7) % 341
    r = 7 ∨ r = 28 ∨ r = 112 ∨ r = 107 ∨ r = 87 := by
  induction j with
  | zero => decide
  | succ j ih =>
    dsimp only at ih ⊢
    have h : 4 ^ (j + 1) * 7 % 341 = (4 ^ j * 7 % 341 * 4) % 341 := by
      rw [Nat.mod_mul_mod, pow_succ]
      ac_rfl
    rw [h]
    rcases ih with h | h | h | h | h <;> rw [h] <;> decide

/-- Exactly 341 is the smallest positive odd coefficient coprime to fifteen which
has an entire positive orbit in the permitted third of the interval. -/
theorem firstSurvivorFour_proof : firstSurvivorFour := by
  constructor
  · refine ⟨by decide, by decide, by decide, 7, by decide, by decide, ?_⟩
    intro j
    change (4 ^ j * 7 % 341) * 3 ≤ 341
    rcases orbit_341 j with h | h | h | h | h <;> rw [h] <;> decide
  · rintro m ⟨hm, h₃, h₅, a, ha, ham, hg⟩
    by_contra! hl
    have hh := (List.all_eq_true.mp checked) m (List.mem_range.mpr hl)
    have hodd := Nat.odd_iff.mp hm
    have h₃' := mt Nat.dvd_of_mod_eq_zero h₃
    have h₅' := mt Nat.dvd_of_mod_eq_zero h₅
    have hn : ∀ t < m / 3, separates m (t + 1) = true := by
      simpa [passesCheck, hodd, h₃', h₅'] using hh
    have h₀ := hg 0
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt ham] at h₀
    change a * 3 ≤ m at h₀
    have hpos : a - 1 < m / 3 := by omega
    have hs := hn (a - 1) hpos
    rw [Nat.sub_add_cancel ha] at hs
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hs
    have hbad := of_decide_eq_true hj
    exact (Nat.not_lt_of_ge (hg j)) hbad

/-- None of the periodic-word multipliers for base four divides 341. -/
theorem not_periodicMultiplier_dvd_341 (T : ℕ) (hT : 0 < T) :
    ¬periodicMultiplier 2 T ∣ 341 := by
  have hx : 1 < 2 ^ T := Nat.one_lt_pow (by omega) (by decide)
  have hmul : periodicMultiplier 2 T = 2 ^ T + 1 := by
    unfold periodicMultiplier
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [show (2 ^ 2) ^ T = (2 ^ T) ^ 2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hx)
    rw [hu, pow_two]
    simp only [Nat.add_sub_cancel_left]
    have h : (1 + u) * (1 + u) = 1 + (1 + u + 1) * u := by ring
    rw [h, Nat.add_sub_cancel_left]
  rw [hmul]
  intro hd
  have hh := Nat.le_of_dvd (by decide : 0 < 341) hd
  have ht : T < 9 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  interval_cases T <;> norm_num at hd

/-- A rational sparse tail on the grid with denominator 341·31 already lies on the
smaller grid with denominator 341. Ten orbit positions suffice. -/
theorem dvd_of_liftedOrbit_341 {a : ℕ} (ha : a < 10571)
    (h : ∀ j < 10, (4 ^ j * a % 10571) * 3 ≤ 10571) : 31 ∣ a := by
  have h₀ := h 0 (by decide)
  simp only [pow_zero, one_mul, Nat.mod_eq_of_lt ha] at h₀
  have hcheck : (List.range 3524).all (fun t ↦ t % 31 == 0 ||
      (List.range 10).any (fun j ↦ decide (10571 < (4 ^ j * t % 10571) * 3))) = true := by
    set_option maxRecDepth 30000 in decide
  have hh := List.all_eq_true.mp hcheck a (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp hh with hd | hs
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
  · obtain ⟨j, hj, hb⟩ := List.any_eq_true.mp hs
    exact False.elim ((Nat.not_lt_of_ge (h j (List.mem_range.mp hj))) (of_decide_eq_true hb))

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.firstSurvivorFour_proof

#print axioms RokickiConstant.CrossBase.not_periodicMultiplier_dvd_341

#print axioms RokickiConstant.CrossBase.dvd_of_liftedOrbit_341
