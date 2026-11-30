/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThirdGridApproximation
import RokickiConstantPNT.DigitDensity

/-! # From admissible clusters in short intervals to the third-grid rate -/

open Filter Topology Real Finset

namespace RokickiConstant.ThirdGrid

/-- Affine forms with common slope have no fixed prime divisor of their product. -/
def Admissible {k : ℕ} (W : ℕ) (b : Fin k → ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ z : ZMod q, ∀ i, (W : ZMod q) * z + b i ≠ 0

/-- Existence-only specialization of Maynard's Theorem 3.4, with two primes and a
window of length at most the ceiling of X^(2/3). The tuple and slope are fixed as X varies. -/
def ShortIntervalClusters : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (W : ℕ) (b : Fin k → ℕ), 0 < W → Function.Injective b →
    Admissible W b → ∀ᶠ X : ℕ in atTop, ∃ t : ℕ, X ≤ t ∧
      t ≤ X + ⌈(X : ℝ) ^ (2 / 3 : ℝ)⌉₊ ∧
        ∃ i j, i ≠ j ∧ (W * t + b i).Prime ∧ (W * t + b j).Prime

/-- Restrict a progression to one residue class modulo a fresh prime. It masks the
unselected offset and preserves admissibility of the surviving forms. -/
private theorem mask_offset {k W c H h : ℕ} {b : Fin k → ℕ} (hW : 0 < W)
    (hH : ∀ i, b i ≤ H) (hh : h ≤ H) (hmiss : ∀ i, b i ≠ h)
    (had : Admissible W fun i ↦ c + b i) :
    ∃ l a : ℕ, l.Prime ∧ l ∣ W * l ∧ l ∣ W * a + c + h ∧
      Admissible (W * l) (fun i ↦ W * a + c + b i) := by
  obtain ⟨l, hbig, hl⟩ := Nat.exists_infinite_primes (max W H + 1)
  have hwl : W < l := by omega
  have hHl : H < l := by omega
  let : Fact l.Prime := ⟨hl⟩
  have hw : (W : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ (Nat.le_of_dvd hW hd).not_gt hwl
  let r := -((c : ZMod l) + h) / W
  let a := r.val
  have hr : (W : ZMod l) * a + c + h = 0 := by
    change (W : ZMod l) * (r.val : ZMod l) + c + h = 0
    rw [ZMod.natCast_zmod_val]
    dsimp [r]
    field_simp
    ring
  refine ⟨l, a, hl, dvd_mul_left _ _, (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hr), ?_⟩
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  by_cases he : q = l
  · subst q
    refine ⟨0, fun i hi ↦ ?_⟩
    push_cast at hi
    simp only [mul_zero, zero_add] at hi
    have heq : (b i : ZMod l) = h := by linear_combination hi - hr
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
    change b i % l = h % l at hm
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hH i) hHl), Nat.mod_eq_of_lt (by omega)] at hm
    exact hmiss i hm
  · have hlq : (l : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq hq hl).mp hd)
    obtain ⟨z, hz⟩ := had q hq
    refine ⟨(z - a) / l, fun i hi ↦ hz i ?_⟩
    push_cast at hi ⊢
    field_simp at hi
    linear_combination hi

private theorem base_admissible (k m u : ℕ) (hm : 0 < m) (hu : u.Prime) (hbig : m * k.factorial < u) :
    Admissible (m * k.factorial) (fun i : Fin k ↦ u + (i.val + 1) * (m * k.factorial)) := by
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  let D := m * k.factorial
  by_cases hw : (D : ZMod q) = 0
  · refine ⟨0, fun i ↦ ?_⟩
    change (D : ZMod q) * 0 + ((u + (i.val + 1) * D : ℕ) : ZMod q) ≠ 0
    push_cast
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hw
    have hD : 0 < D := Nat.mul_pos hm (Nat.factorial_pos _)
    have hqu : (u : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hu).mp h
      exact (Nat.le_of_dvd hD hd).not_gt hbig
    simp [hw, hqu]
  · have hqk : k < q := by
      by_contra! h
      exact hw ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right
        (Nat.dvd_factorial hq.pos h) m))
    refine ⟨-(u : ZMod q) / D, fun i hi ↦ ?_⟩
    have hn : (((i.val + 1 : ℕ) : ZMod q) * D) ≠ 0 := mul_ne_zero (by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ (Nat.le_of_dvd (Nat.zero_lt_succ _) h).not_gt (by omega)) hw
    apply hn
    change (D : ZMod q) * (-(u : ZMod q) / D) + ((u + (i.val + 1) * D : ℕ) : ZMod q) = 0 at hi
    push_cast at hi ⊢
    field_simp at hi
    linear_combination hi

/-- Mask a finite set of unwanted offsets by distinct prime divisors of the slope. -/
private theorem mask_finset {k D H u : ℕ} {b : Fin k → ℕ} (hD : 0 < D) (hH : ∀ i, b i ≤ H)
    (had : Admissible D fun i ↦ u + b i) (S : Finset ℕ)
    (hS : ∀ h ∈ S, h ≤ H ∧ ∀ i, b i ≠ h) :
    ∃ W c : ℕ, 0 < W ∧ D ∣ W ∧ c % D = u % D ∧
      Admissible W (fun i ↦ c + b i) ∧
      ∀ h ∈ S, ∃ q, q.Prime ∧ q ∣ W ∧ q ∣ c + h := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D, u, hD, dvd_refl _, rfl, had, by simp⟩
  | @insert h S _ ih =>
    obtain ⟨W, c, hW, hDW, hc, ha, hm⟩ := ih fun x hx ↦ hS x (mem_insert_of_mem hx)
    obtain ⟨hle, hmiss⟩ := hS h (mem_insert_self _ _)
    obtain ⟨l, a, hl, hld, hkill, hal⟩ := mask_offset hW hH hle hmiss ha
    refine ⟨W * l, W * a + c, Nat.mul_pos hW hl.pos, hDW.trans (dvd_mul_right _ _), ?_, hal, ?_⟩
    · exact (Nat.ModEq.modulus_mul_add (m := W) (a := a) (b := c) |>.of_dvd hDW).trans hc
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨l, hl, hld, hkill⟩
      · obtain ⟨q, hq, hqW, hqc⟩ := hm _ hx
        exact ⟨q, hq, hqW.trans (dvd_mul_right _ _), by
          rw [add_assoc]; exact dvd_add (dvd_mul_of_dvd_left hqW _) hqc⟩

/-- A fixed admissible tuple whose only prime values in its translated window
can occur in a specified reduced residue class. -/
theorem exists_masked_tuple_modEq (k m a : ℕ) (hm₁ : 1 < m) (ha : a.Coprime m) :
    ∃ (W c H : ℕ) (b : Fin k → ℕ), 1 < W ∧ Function.Injective b ∧
      (∀ i, b i ≤ H) ∧ Admissible W (fun i ↦ c + b i) ∧
      ∀ t ≥ 2, ∀ h ≤ H, (W * t + c + h).Prime → W * t + c + h ≡ a [MOD m] := by
  let D := m * k.factorial
  have hD : 0 < D := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  let b := fun i : Fin k ↦ (i.val + 1) * D
  let H := k * D
  have hH (i : Fin k) : b i ≤ H := Nat.mul_le_mul_right _ i.isLt
  let S := (range (H + 1)).filter fun h ↦ ∀ i, b i ≠ h
  obtain ⟨u, huD, hprime, hua⟩ := Nat.forall_exists_prime_gt_and_modEq D (by omega : m ≠ 0) ha
  obtain ⟨W, c, hW, hDW, hc, had, hm⟩ := mask_finset hD hH
    (base_admissible k m u (by omega) hprime huD) S (by
    intro h hh
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hh
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁), h₂⟩)
  have hlarge : 1 < W := by
    have := Nat.le_of_dvd hW hDW
    have := Nat.le_mul_of_pos_right m (Nat.factorial_pos k)
    dsimp [D] at *
    omega
  refine ⟨W, c, H, b, hlarge, fun i j h ↦ Fin.ext (by
    change (i.val + 1) * D = (j.val + 1) * D at h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hD h)), hH, had, ?_⟩
  intro t ht h hle hp
  by_cases hmem : h ∈ S
  · obtain ⟨q, hq, hqW, hqc⟩ := hm h hmem
    have hd : q ∣ W * t + c + h := by rw [add_assoc]; exact dvd_add (dvd_mul_of_dvd_left hqW _) hqc
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    have := Nat.le_of_dvd hW hqW
    nlinarith
  · obtain ⟨i, rfl⟩ : ∃ i, b i = h := by
      by_contra! hmiss
      exact hmem (mem_filter.mpr ⟨mem_range.mpr (by omega), hmiss⟩)
    have hmD : m ∣ D := dvd_mul_right _ _
    have hmW := hmD.trans hDW
    have hmc : c ≡ u [MOD m] := (show c ≡ u [MOD D] from hc).of_dvd hmD
    have hmb : m ∣ b i := hmD.trans (dvd_mul_left _ _)
    have hmod : W * t + c + b i ≡ c [MOD m] := by
      change (W * t + c + b i) % m = c % m
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hmb, add_zero, Nat.mod_mod]
      exact (Nat.ModEq.modulus_mul_add (m := W) (a := t) (b := c)).of_dvd hmW
    exact (hmod.trans hmc).trans hua

/-- The class-one modulus-four specialization used for equal prime digits. -/
theorem exists_masked_tuple (k : ℕ) :
    ∃ (W c H : ℕ) (b : Fin k → ℕ), 1 < W ∧ Function.Injective b ∧
      (∀ i, b i ≤ H) ∧ Admissible W (fun i ↦ c + b i) ∧
      ∀ t ≥ 2, ∀ h ≤ H, (W * t + c + h).Prime → (W * t + c + h) % 4 = 1 :=
  exists_masked_tuple_modEq k 4 1 (by decide) (by decide)

/-- Sublinear height windows of fixed exponent less than one have sublinear length in prime index,
even if each intervening integer is counted. -/
theorem tendsto_prime_rpow_div {θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun n : ℕ ↦ (oddPrime n : ℝ) ^ θ / n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ ↦ (oddPrime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddPrime_strictMono.tendsto_atTop
  have hcount := (PNT.tendsto_classCount_mul_log_div (q := 1) (a := 0)
    (by decide) (by decide) (by decide)).comp oddPrime_strictMono.tendsto_atTop
  have hclass (n : ℕ) : PNT.classCount 1 0 (oddPrime n) = n+1 := by
    simpa [PNT.classCount, oddPrime, Nat.mod_one, Nat.primeCounting', Nat.count_eq_card_filter_range]
      using Nat.primeCounting'_nth_eq (n+1)
  have hcnt : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) /
      ((oddPrime n : ℝ) / Real.log (oddPrime n))) atTop (𝓝 1) := by
    simpa [Function.comp_def, hclass, div_div_eq_mul_div] using hcount
  have hlog := (isLittleO_log_rpow_atTop (show 0 < 1 - θ by linarith)).tendsto_div_nhds_zero.comp hp
  have hf : Tendsto (fun n : ℕ ↦ (oddPrime n : ℝ) ^ θ / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from (by simpa using hlog.div hcnt one_ne_zero)).congr ?_
    intro n
    have hp' : (0 : ℝ) < oddPrime n := by exact_mod_cast oddPrime_pos n
    have hlog' : Real.log (oddPrime n) ≠ 0 := (Real.log_pos (by
      exact_mod_cast (Nat.prime_nth_prime (n + 1)).one_lt)).ne'
    have hpw : (oddPrime n : ℝ) ^ (1 - θ) * (oddPrime n : ℝ) ^ θ = oddPrime n := by
      rw [← Real.rpow_add hp', show (1 - θ) + θ = 1 by ring, Real.rpow_one]
    simp only [Function.comp_apply, Pi.div_apply]
    field_simp
    linear_combination -hpw
  have hcorr := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from (by simpa using hf.mul hcorr)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp

theorem tendsto_window_div (W C : ℕ) :
    Tendsto (fun N : ℕ ↦ ((W * ⌈(oddPrime N : ℝ) ^ (2 / 3 : ℝ)⌉₊ + C : ℕ) : ℝ) / N)
      atTop (𝓝 0) := by
  have hu := ((tendsto_prime_rpow_div (θ := 2 / 3) (by norm_num)).const_mul (W : ℝ)).add
    (tendsto_const_div_atTop_nhds_zero_nat (W + C : ℝ))
  apply squeeze_zero (fun _ ↦ by positivity) _ (by simpa using hu)
  intro N
  push_cast
  have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (oddPrime N : ℝ) ^ (2 / 3 : ℝ))).le
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) W)]

/-- Locate a translated window relative to the starting prime and bound its height. -/
theorem cluster_window_bounds {N W c H t : ℕ} {θ : ℝ} (hW : 1 < W)
    (ht : oddPrime N / W + 1 ≤ t)
    (ht' : t ≤ (oddPrime N / W + 1) + ⌈((oddPrime N / W + 1 : ℕ) : ℝ) ^ θ⌉₊) (hθ : 0 ≤ θ := by positivity) :
    oddPrime N < W * t + c ∧ W * t + c + H ≤ oddPrime N +
      (W * ⌈(oddPrime N : ℝ) ^ θ⌉₊ + (W + c + H)) := by
  constructor
  · have hrem := Nat.mod_add_div (oddPrime N) W
    have hr := Nat.mod_lt (oddPrime N) (by omega : 0 < W)
    have hle := Nat.mul_le_mul_left W ht
    nlinarith
  · have hup : (oddPrime N / W + 1) ≤ oddPrime N := Nat.div_lt_self (oddPrime_pos N) hW
    have hceil : ⌈((oddPrime N / W + 1 : ℕ) : ℝ) ^ θ⌉₊ ≤ ⌈(oddPrime N : ℝ) ^ θ⌉₊ :=
      Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hup) hθ)
    have hle := Nat.mul_le_mul_left W (ht'.trans (Nat.add_le_add_left hceil _))
    rw [Nat.mul_add, Nat.mul_add] at hle
    have hdiv := Nat.mul_div_le (oddPrime N) W
    omega

/-- Two distinct primes in a window of one residue class yield equal consecutive bits. -/
private theorem equal_pair_in_window {N B H U V : ℕ} (hstart : oddPrime N < B)
    (hu : U.Prime) (hv : V.Prime) (hbu : B ≤ U) (huv : U < V) (hvb : V ≤ B + H)
    (hclass : ∀ h ≤ H, (B + h).Prime → (B + h) % 4 = 1) :
    ∃ s, s + oddPrime N ≤ B + H ∧ rokickiDigit (N + s) = rokickiDigit (N + s + 1) := by
  obtain ⟨s, _, hs, _⟩ := exists_oddPrime_add_eq hu (hstart.trans_le hbu)
  obtain ⟨v, _, hv', _⟩ := exists_oddPrime_add_eq hv ((hstart.trans_le hbu).trans huv)
  have hlt : N + s < N + v := oddPrime_strictMono.lt_iff_lt.mp (by rwa [hs, hv'])
  have hn : oddPrime (N + s + 1) ≤ V := hv' ▸ oddPrime_strictMono.monotone (by omega)
  have hnext : U < oddPrime (N + s + 1) := hs ▸ oddPrime_strictMono (Nat.lt_succ_self _)
  have hm (i : ℕ) (hi : B ≤ oddPrime i) (hi' : oddPrime i ≤ B + H) : rokickiDigit i = 0 := by
    apply rokickiDigit_eq_zero_iff.mpr
    have he : B + (oddPrime i - B) = oddPrime i := by omega
    change oddPrime i % 4 = 1
    simpa only [he] using hclass (oddPrime i - B) (by omega) (by rw [he]; exact Nat.prime_nth_prime (i + 1))
  refine ⟨s, ?_, (hm _ (by omega) (by omega)).trans (hm _ (by omega) (by omega)).symm⟩
  have h := oddPrime_strictMono.add_le_nat s N
  rw [Nat.add_comm s N, hs] at h
  omega

/-- The existence-only short-interval cluster theorem suffices for the full nearest-grid
root limit with odd denominator factor three. -/
theorem tendsto_third_grid_error_of_shortIntervalClusters (h : ShortIntervalClusters) :
    Tendsto (fun N : ℕ ↦ |rokickiConstant -
      round (3 * 2 ^ N * rokickiConstant) / (3 * 2 ^ N)| ^ ((N : ℝ)⁻¹)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨k, _, hcl⟩ := h
  obtain ⟨W, c, H, b, hW, hbi, hb, had, hclass⟩ := exists_masked_tuple k
  have hcl' := hcl W (fun i ↦ c + b i) (by omega)
    (fun i j he ↦ hbi (Nat.add_left_cancel he)) had
  let X := fun N ↦ oddPrime N / W + 1
  have hX : Tendsto X atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ((Nat.tendsto_div_const_atTop (by omega : W ≠ 0)).comp
      oddPrime_strictMono.tendsto_atTop)
  apply tendsto_third_grid_error_of_nearby_equal_pairs (tendsto_window_div W (W + c + H))
  filter_upwards [hX hcl', hX (eventually_ge_atTop 2)] with N hN hX₂
  obtain ⟨t, ht, ht', i, j, hij, hi, hj⟩ := hN
  have ht₂ : 2 ≤ t := hX₂.trans ht
  let B := W * t + c
  obtain ⟨hstart, hheight⟩ := cluster_window_bounds (c := c) (H := H) hW ht ht'
  have hpair (u v : Fin k) (h₁ : b u < b v) (hu : (B + b u).Prime) (hv : (B + b v).Prime) :
      ∃ s ≤ W * ⌈(oddPrime N : ℝ) ^ (2 / 3 : ℝ)⌉₊ + (W + c + H),
        rokickiDigit (N + s) = rokickiDigit (N + s + 1) := by
    obtain ⟨s, hs, he⟩ := equal_pair_in_window hstart hu hv (Nat.le_add_right _ _)
      (Nat.add_lt_add_left h₁ _) (Nat.add_le_add_left (hb v) _) (hclass t ht₂)
    exact ⟨s, by omega, he⟩
  rw [← Nat.add_assoc] at hi hj
  rcases lt_or_gt_of_ne (hbi.ne hij) with hlt | hgt
  · exact hpair i j hlt hi hj
  · exact hpair j i hgt hj hi

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.tendsto_third_grid_error_of_shortIntervalClusters
