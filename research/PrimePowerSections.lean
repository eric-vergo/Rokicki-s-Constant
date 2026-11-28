/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePowerSectionTargets

/-! # Residues of odd prime powers at their first variable bit -/

namespace RokickiConstant.ErdosPrimeSeries

private def middleBit (r : ℕ) := if r % 8 = 3 ∨ r % 8 = 5 then 1 else 0

private theorem middleBit_le (r : ℕ) : middleBit r ≤ 1 := by
  unfold middleBit
  split <;> decide

private theorem first_square (r : ℕ) (hr : Odd r) :
    r ^ 2 ≡ 1 + middleBit r * 8 [MOD 16] := by
  have hh : r % 16 < 16 := Nat.mod_lt _ (by decide)
  have he := Nat.odd_iff.mp hr
  change r ^ 2 % 16 = _ % 16
  rw [Nat.pow_mod]
  unfold middleBit
  have h₈ : r % 8 = (r % 16) % 8 := by omega
  rw [h₈]
  interval_cases h : r % 16 <;> first | decide | omega

private theorem lift_square (x b d : ℕ) (h : x ≡ 1 + b * (4 * d) [MOD 8 * d]) :
    x ^ 2 ≡ 1 + b * (8 * d) [MOD 16 * d] := by
  obtain ⟨v, hv⟩ := h.symm.dvd
  push_cast at hv
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-(v + (d : ℤ) * ((b : ℤ) + 2 * v) ^ 2), ?_⟩
  push_cast
  linear_combination -(x + 1 + b * (4 * d) + 8 * d * v : ℤ) * hv

private theorem square_iterate (r e : ℕ) (hr : Odd r) :
    r ^ (2 ^ (e + 1)) ≡ 1 + middleBit r * 2 ^ (e + 3) [MOD 2 ^ (e + 4)] := by
  induction e with
  | zero => exact first_square r hr
  | succ e ih =>
    have ha (j : ℕ) : 2 ^ (e + j) = 2 ^ j * 2 ^ e := by rw [pow_add, mul_comm]
    have h := lift_square (r ^ 2 ^ (e + 1)) (middleBit r) (2 ^ (e + 1))
      (by convert ih using 1 <;> simp only [ha] <;> ring)
    convert h using 1 <;> simp only [← pow_mul, ha] <;> ring

private theorem odd_power_preserves (x b d u : ℕ) (hu : Odd u)
    (hx : x ≡ 1 + b * (2 * d) [MOD 4 * d]) :
    x ^ u ≡ 1 + b * (2 * d) [MOD 4 * d] := by
  have hs : (1 + b * (2 * d)) ^ 2 ≡ 1 [MOD 4 * d] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-((b : ℤ) + b ^ 2 * d), ?_⟩
    push_cast
    ring
  obtain ⟨v, rfl⟩ := hu
  rw [pow_succ, pow_mul]
  simpa using (((hx.pow 2).trans hs).pow v).mul hx

/-- The exact two residues of odd powers with positive two-adic exponent. -/
theorem evenPowerThreshold : EvenPowerThreshold := by
  intro e u r hu hr
  have ha (j : ℕ) : 2 ^ (e + j) = 2 ^ j * 2 ^ e := by rw [pow_add, mul_comm]
  have hs := odd_power_preserves (r ^ 2 ^ (e + 1)) (middleBit r) (2 ^ (e+2)) u hu
    (by convert square_iterate r e hr using 1 <;> simp only [ha] <;> ring)
  have hh : r ^ (2 ^ (e + 1) * u) ≡ 1 + middleBit r * 2 ^ (e + 3) [MOD 2 ^ (e + 4)] := by
    rw [pow_mul]
    convert hs using 1 <;> simp only [ha] <;> ring
  have hb := middleBit_le r
  have hpos : 0 < 2 ^ e := by positivity
  change _ % _ = _ % _ at hh
  rw [Nat.mod_eq_of_lt (a := 1 + middleBit r * 2 ^ (e+3))
    (by rw [ha, ha]; norm_num; nlinarith)] at hh
  exact hh

private theorem oddPrime_isOdd (n : ℕ) : Odd (oddPrime n) := by
  apply Nat.odd_iff.mpr
  rcases oddPrime_mod_four n with hh | hh <;> omega

private theorem irrational_iff_depth {d t : ℕ} (hd : 2 ≤ d)
    (hs : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k))
    (hl : ∀ r, Odd r → r ^ t ≡ 1 [MOD 2 ^ (d - 1)])
    (hu : ¬ (3 ^ t ≡ 1 [MOD 2 ^ d])) (k : ℕ) :
    Irrational (powerSection t k) ↔ d ≤ k := by
  by_cases hk : d ≤ k
  · simp only [hk, iff_true]
    have hk₁ : 1 ≤ k := by omega
    let w : (ZMod (2 ^ k))ˣ → ℚ := fun u ↦ ((u : ZMod (2 ^ k)).val ^ t % 2 ^ k : ℕ)
    have hw (n : ℕ) : w (coprimePrimeUnit (2 ^ k) n) = (oddPrime n ^ t % 2 ^ k : ℕ) := by
      simp only [w, coe_coprimePrimeUnit, ZMod.val_natCast, coprimePrime_two_pow hk₁]
      rw [← Nat.pow_mod]
    have hirr := (hs k (by omega)).irrational_weightedResidueConstant (b := 2) le_rfl
      (w := w) (by
        refine ⟨coprimePrimeUnit (2 ^ k) 0, 1, ?_⟩
        rw [hw, oddPrime_zero]
        have hlt : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
        have : Fact (1 < 2 ^ k) := ⟨hlt⟩
        simp only [w, Units.val_one, ZMod.val_one, one_pow]
        intro he
        apply hu
        exact Nat.ModEq.of_dvd (pow_dvd_pow _ hk) (by exact_mod_cast he : 3 ^ t ≡ 1 [MOD 2 ^ k]))
    rintro ⟨q, hq⟩
    apply hirr
    refine ⟨2 * q - 2 ^ t, ?_⟩
    push_cast
    unfold Real.weightedResidueConstant
    simp_rw [hw]
    push_cast
    unfold powerSection at hq
    linarith
  · simp only [hk, iff_false]
    have hall (n : ℕ) : oddPrime n ^ t % 2 ^ k = 1 % 2 ^ k :=
      (hl _ (oddPrime_isOdd n)).of_dvd (pow_dvd_pow 2 (by omega))
    intro hi
    apply hi
    refine ⟨2 ^ t / 2 + (1 % 2 ^ k : ℕ) / 2, ?_⟩
    unfold powerSection
    simp_rw [hall]
    have hh := tsum_const_div_pow (b := 2) le_rfl (1 % 2 ^ k : ℕ)
    norm_num at hh
    push_cast
    rw [hh]

private theorem odd_power_mod_four {t r : ℕ} (ht : Odd t) (hr : Odd r) :
    r ^ t ≡ r [MOD 4] := by
  have h₂ : r ^ 2 ≡ 1 [MOD 4] := by
    have he := Nat.odd_iff.mp hr
    change r ^ 2 % 4 = 1
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt r (by decide : 0 < 4)
    interval_cases h : r % 4 <;> first | decide | omega
  obtain ⟨s, rfl⟩ := ht
  rw [pow_succ, pow_mul]
  simpa using (h₂.pow s).mul (Nat.ModEq.refl r)

/-- The complete finite-section threshold classification under the prime-run inputs. -/
theorem powerSectionIrrationality (hs : ∀ k, 2 ≤ k → ShiuHypothesis (2 ^ k)) :
    PowerSectionIrrationality := by
  constructor
  · intro t k ht
    apply irrational_iff_depth (d := 2) le_rfl hs _ _ k
    · intro r hr
      exact Nat.odd_iff.mp (hr.pow (n := t))
    · have he := odd_power_mod_four (r := 3) ht (by decide)
      intro h
      exact (by decide : ¬ (3 ≡ 1 [MOD 4])) (he.symm.trans h)
  · intro e u k hu
    apply irrational_iff_depth (d := e + 4) (by omega) hs _ _ k
    · intro r hr
      have h := evenPowerThreshold e u r hu hr
      have hd : 2 ^ (e + 3) ∣ 2 ^ (e + 4) := pow_dvd_pow _ (by omega)
      have he := congrArg (fun n : ℕ ↦ n % 2 ^ (e + 3)) h
      simp only [Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_right] at he
      exact he
    · have h := evenPowerThreshold e u 3 hu (by decide)
      change 3 ^ _ % _ = 1 + 1 * 2 ^ (e + 3) at h
      rw [one_mul] at h
      change ¬ (_ % _ = 1 % _)
      rw [h, Nat.mod_eq_of_lt (a := 1) (Nat.one_lt_two_pow (by omega))]
      have : 0 < 2 ^ (e+3) := by positivity
      omega

/-- For every odd exponent, its first irrational section reads the original constant. -/
theorem powerSection_two_of_odd {t : ℕ} (ht : Odd t) :
    powerSection t 2 = 2 ^ t / 2 + 1 / 2 + Real.rokickiConstant := by
  have he (n : ℕ) : oddPrime n ^ t % 2 ^ 2 = oddPrime n % 2 ^ 2 :=
    odd_power_mod_four ht (oddPrime_isOdd n)
  have hb := bitSection_two
  unfold powerSection bitSection at *
  simp_rw [he]
  linarith

/-- The binary reading of the odd primes that are 3 or 5 modulo eight. -/
noncomputable def threeFiveReading : ℝ :=
  ∑' n : ℕ, ((if oddPrime n % 8 = 3 ∨ oddPrime n % 8 = 5 then 1 else 0 : ℕ) : ℝ) /
    2 ^ (n + 1)

/-- The first irrational section at an even exponent reads the mod-eight indicator,
with the initial prime handled separately. -/
theorem powerSection_even_threshold (e u : ℕ) (hu : Odd u) :
    powerSection (2 ^ (e + 1) * u) (e + 4) =
      2 ^ (2 ^ (e + 1) * u) / 2 + 1 / 2 + 2 ^ (e + 2) * threeFiveReading := by
  let b (n : ℕ) := middleBit (oddPrime n)
  have hs : Summable (fun n : ℕ ↦ (b n : ℝ) / 2 ^ (n+1)) := by
    simpa using summable_binaryTail (d := b) (fun n ↦ middleBit_le _) 0
  have h₁ : Summable (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n+1)) := by
    simpa using summable_binaryTail (d := fun _ ↦ 1) (fun _ ↦ le_rfl) 0
  have he (n : ℕ) : ((oddPrime n ^ (2 ^ (e+1)*u) % 2 ^ (e+4) : ℕ) : ℝ) / 2 ^ (n+1) =
      1 / 2 ^ (n+1) + (2 : ℝ) ^ (e+3) * ((b n : ℝ) / 2 ^ (n+1)) := by
    rw [show oddPrime n ^ (2 ^ (e+1)*u) % 2 ^ (e+4) =
      1 + b n * 2 ^ (e+3) from evenPowerThreshold e u _ hu (oddPrime_isOdd n)]
    push_cast
    ring
  unfold powerSection
  rw [tsum_congr he, h₁.tsum_add (hs.mul_left _), tsum_mul_left]
  have hc : (∑' n : ℕ, 1 / (2 : ℝ) ^ (n + 1)) = 1 := by
    exact (tsum_const_div_pow (b := 2) le_rfl 1).trans (by norm_num)
  rw [hc]
  change _ + (1 + _ * threeFiveReading) / 2 = _
  rw [show e+3 = (e+2)+1 by omega, pow_succ]
  ring

end RokickiConstant.ErdosPrimeSeries
