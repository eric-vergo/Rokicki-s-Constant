/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseIrrationalityTargets

/-! # Period preservation for a sparse rational tail -/

namespace RokickiConstant.CrossBase

/-- A modular arithmetic progression contained in the lower open half of the grid is constant. -/
private theorem dvd_step_of_short_orbit {q a s : ℕ} (hq : 0 < q)
    (hh : ∀ t : ℕ, 2 * ((a + t * s) % q) < q) : q ∣ s := by
  let r (t : ℕ) := (a + t * s) % q
  have hr (t : ℕ) : r t ≡ a + t * s [MOD q] := Nat.mod_modEq _ _
  have hstep (t : ℕ) : r (t + 1) + r 0 = r t + r 1 := by
    have hmod : r (t + 1) + r 0 ≡ r t + r 1 [MOD q] := calc
      _ ≡ (a + (t + 1) * s) + (a + 0 * s) [MOD q] := (hr _).add (hr _)
      _ = (a + t * s) + (a + 1 * s) := by ring
      _ ≡ _ [MOD q] := ((hr _).add (hr _)).symm
    have bound (i j : ℕ) : r i + r j < q := by
      have hi := hh i
      have hj := hh j
      dsimp [r]
      omega
    exact hmod.eq_of_lt_of_lt (bound _ _) (bound _ _)
  have hlin (t : ℕ) : (r t : ℤ) = r 0 + (t : ℤ) * ((r 1 : ℤ) - r 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h : (r (t + 1) : ℤ) + r 0 = r t + r 1 := by exact_mod_cast hstep t
      push_cast
      linear_combination h + ih
  have hcycle : r q = r 0 := by simp [r, Nat.add_mod]
  have hh' := hlin q
  rw [hcycle] at hh'
  have hprod : (q : ℤ) * ((r 1 : ℤ) - r 0) = 0 := by linarith
  have hzero := (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hq.ne')
  have heq : r 1 = r 0 := by omega
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' a
  simpa [r, Nat.ModEq] using heq

/-- If a sparse numerator is on the enlarged rational grid, its period already divides H. -/
theorem sparseGridPeriod_proof : sparseGridPeriod := by
  intro b H m M a hb hH hm hM hdiv hMpow horbit
  obtain ⟨J, hJ⟩ := hMpow
  let u := M * J
  let q := m * M
  have hu : b ^ H = 1 + u := by
    have hpos := Nat.one_le_pow H b (by omega)
    dsimp [u]
    omega
  have hsquare : q ∣ u * u := by
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨c * J * J, ?_⟩
    dsimp [q, u]
    rw [hc]
    ring
  have hlinear (t : ℕ) : (b ^ H) ^ t ≡ 1 + t * u [MOD q] := by
    rw [hu]
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ih =>
      calc
        _ ≡ (1 + t * u) * (1 + u) [MOD q] := by rw [pow_succ]; exact ih.mul_right _
        _ = (1 + (t + 1) * u) + t * (u * u) := by ring
        _ ≡ (1 + (t + 1) * u) + t * 0 [MOD q] :=
          ((Nat.modEq_zero_iff_dvd.mpr hsquare).mul_left _).add_left _
        _ = _ := by simp
  have hadd (t : ℕ) : b ^ (H * t) * a ≡ a + t * (u * a) [MOD q] := by
    rw [pow_mul, ← mul_assoc, ← one_add_mul]
    exact (hlinear t).mul_right a
  have hshort (t : ℕ) : 2 * ((a + t * (u * a)) % q) < q := by
    rw [← show b ^ (H * t) * a % q = _ from hadd t]
    exact horbit _
  have hdone := dvd_step_of_short_orbit (Nat.mul_pos hm hM) hshort
  change q ∣ (b ^ H - 1) * a
  simpa [hu] using hdone

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.sparseGridPeriod_proof
