/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThirdGridPrimeClusters
import RokickiConstant.General.BitCoordinates

/-! # Counting distinct equal prime-digit pairs from translated prime clusters -/

open Finset Real Filter Topology
namespace RokickiConstant.ThirdGrid

/-- Starting primes of consecutive odd primes, both in [P,Q] and in the specified
residue class modulo m, with gap at most H. -/
noncomputable def classPairStarts (m a P Q H : ℕ) : Finset ℕ := by
  classical
  exact (Icc P Q).filter fun p ↦ ∃ i, oddPrime i = p ∧ oddPrime (i + 1) ≤ Q ∧
    oddPrime (i + 1) - p ≤ H ∧ p ≡ a [MOD m] ∧ oddPrime (i + 1) ≡ a [MOD m]

/-- The lower candidate in a masked two-prime cluster starts a genuine consecutive pair.
Both primes lie inside the chosen window. -/
private theorem lower_mem_classPairStarts {m a P Q B H U V : ℕ} (hP : 3 ≤ P)
    (hB : P ≤ B) (hH : B + H ≤ Q) (hbu : B ≤ U) (huv : U < V) (hvb : V ≤ B + H)
    (hu : U.Prime) (hv : V.Prime) (hm : ∀ x ≤ H, (B + x).Prime → (B + x) ≡ a [MOD m]) :
    U ∈ classPairStarts m a P Q H := by
  classical
  obtain ⟨i, hi⟩ := exists_oddPrime_eq hu (by omega)
  obtain ⟨j, hj⟩ := exists_oddPrime_eq hv (by omega)
  have hij : i < j := oddPrime_strictMono.lt_iff_lt.mp (by rwa [hi, hj])
  have hn : oddPrime (i + 1) ≤ V := hj ▸ oddPrime_strictMono.monotone hij
  have hnext : U < oddPrime (i + 1) := hi ▸ oddPrime_strictMono (Nat.lt_succ_self _)
  have hz (u : ℕ) (hl : B ≤ oddPrime u) (hh : oddPrime u ≤ B + H) : oddPrime u ≡ a [MOD m] := by
    have he : B + (oddPrime u - B) = oddPrime u := by omega
    simpa only [he] using hm (oddPrime u - B) (by omega) (by rw [he]; exact Nat.prime_nth_prime _)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, i, hi, by omega, by omega,
    hi ▸ hz i (by omega) (by omega), hz (i + 1) (by omega) (by omega)⟩

/-- A starting prime can be reported by at most k translated clusters: its candidate
index and its value uniquely determine the translation parameter. -/
theorem card_le_mul_classPairStarts {m a P Q W c H k : ℕ} (S : Finset ℕ) (b : Fin k → ℕ)
    (hP : 3 ≤ P) (hW : 0 < W) (hb : ∀ i, b i ≤ H)
    (hl : ∀ t ∈ S, P ≤ W * t + c) (hu : ∀ t ∈ S, W * t + c + H ≤ Q)
    (hm : ∀ t ∈ S, ∀ x ≤ H, (W * t + c + x).Prime → (W * t + c + x) ≡ a [MOD m])
    (hc : ∀ t ∈ S, ∃ i j, b i < b j ∧ (W * t + c + b i).Prime ∧ (W * t + c + b j).Prime) :
    S.card ≤ k * (classPairStarts m a P Q H).card := by
  classical
  have hs (t : S) : ∃ i, W * t.val + c + b i ∈ classPairStarts m a P Q H := by
    obtain ⟨i, j, hij, hi, hj⟩ := hc t t.property
    exact ⟨i, lower_mem_classPairStarts hP (hl t t.property) (hu t t.property)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left hij _) (Nat.add_le_add_left (hb j) _)
      hi hj (hm t t.property)⟩
  choose idx hidx using hs
  let f (t : S) : Fin k × (classPairStarts m a P Q H) :=
    (idx t, ⟨W * t.val + c + b (idx t), hidx t⟩)
  have hf : Function.Injective f := by
    intro t u he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg (fun v : Fin k × (classPairStarts m a P Q H) ↦ v.2.val) he
    change idx t = idx u at he₁
    change W * t.val + c + b (idx t) = W * u.val + c + b (idx u) at he₂
    rw [he₁] at he₂
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel (Nat.add_right_cancel he₂)))
  simpa using Fintype.card_le_of_injective f hf

/-- The original modulus-four class-one count. -/
noncomputable abbrev zeroPairStarts := classPairStarts 4 1

/-- At most k translations report each start of a 00 pair. -/
theorem card_le_mul_zeroPairStarts {P Q W c H k : ℕ} (S : Finset ℕ) (b : Fin k → ℕ)
    (hP : 3 ≤ P) (hW : 0 < W) (hb : ∀ i, b i ≤ H)
    (hl : ∀ t ∈ S, P ≤ W * t + c) (hu : ∀ t ∈ S, W * t + c + H ≤ Q)
    (hm : ∀ t ∈ S, ∀ x ≤ H, (W * t + c + x).Prime → (W * t + c + x) % 4 = 1)
    (hc : ∀ t ∈ S, ∃ i j, b i < b j ∧ (W * t + c + b i).Prime ∧ (W * t + c + b j).Prime) :
    S.card ≤ k * (zeroPairStarts P Q H).card :=
  card_le_mul_classPairStarts S b hP hW hb hl hu hm hc

/-- Uniform short-interval lower counts for actual consecutive odd primes. Both endpoints
are in the prescribed interval and residue class, and the gap bound is independent of P,Y. -/
def LocalPairLowerBound : Prop :=
  ∀ (m a : ℕ), 1 < m → a.Coprime m → ∀ δ : ℝ, 0 < δ → δ < 5 / 12 →
    ∃ (k H : ℕ) (c : ℝ), 0 < k ∧ 0 < H ∧ 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ Y : ℕ, (P : ℝ) ^ (7 / 12 + δ) ≤ Y → Y ≤ P →
        c * Y / (log P) ^ k ≤ (classPairStarts m a P (P + Y) H).card

/-- Translation parameters with at least two prime values in a fixed tuple. -/
noncomputable def clusterParameters (W : ℕ) (b : Fin k → ℕ) (X y : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (X + y)).filter fun t ↦ ∃ i j, b i < b j ∧ (W * t + b i).Prime ∧ (W * t + b j).Prime

/-- The counting specialization of Maynard's Theorem 3.4 to two prime values,
natural endpoints and fixed tuples with a common positive slope. -/
def ShortIntervalClusterCounts : Prop :=
  ∀ η : ℝ, 0 < η → η < 5 / 12 → ∃ k : ℕ, 0 < k ∧
    ∀ (W : ℕ) (b : Fin k → ℕ), 0 < W → Function.Injective b → Admissible W b →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (X : ℝ) ^ (7 / 12 + η) ≤ y → y ≤ X →
        A * y / (log X) ^ k ≤ (clusterParameters W b X y).card

/-- The published short-interval cluster count implies a uniform lower bound for the
number of distinct actual bounded-gap consecutive pairs in every reduced residue class. -/
theorem localPairLowerBound_of_shortIntervalClusterCounts (hc : ShortIntervalClusterCounts) :
    LocalPairLowerBound := by
  classical
  intro m a hm ha δ hδ hδ'
  obtain ⟨k, hk, hcl⟩ := hc (δ / 2) (by positivity) (by linarith)
  obtain ⟨W, c, H, b, hW, hb, hH, had, hmask⟩ := exists_masked_tuple_modEq k m a hm ha
  obtain ⟨A, hA, hav⟩ := hcl W (fun i ↦ c + b i) (by omega)
    (fun i j he ↦ hb (Nat.add_left_cancel he)) had
  have hw : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨k, H + 1, A / (4 * W * k), hk, by omega, by positivity, ?_⟩
  let X := fun P : ℕ ↦ P / W + 1
  have hX : Tendsto X atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega : W ≠ 0))
  have hslack := (tendsto_rpow_atTop (half_pos hδ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwide := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 7 / 12 + δ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hX hav, hX (eventually_ge_atTop 2), hslack (eventually_ge_atTop (4 * W : ℝ)),
    hwide (eventually_ge_atTop ((2 * (W + c + H + 1) : ℕ) : ℝ)), eventually_ge_atTop 3]
      with P hc' hX₂ hsl hwid hP
  intro Y hY hYP
  let y := Y / (2 * W)
  have hY₀ : 2 * (W + c + H + 1) ≤ Y := by exact_mod_cast hwid.trans hY
  have hwy : 2 * W ≤ Y := by omega
  have hy : 1 ≤ y := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * W)).mpr (by simpa using hwy)
  have hfloor : 2 * W * y ≤ Y := Nat.mul_div_le _ _
  have hceil : Y ≤ 4 * W * y := by
    have hr := Nat.mod_lt Y (by omega : 0 < 2 * W)
    have he := Nat.mod_add_div Y (2 * W)
    change Y % (2 * W) + 2 * W * y = Y at he
    nlinarith
  have hXP : X P ≤ P := Nat.div_lt_self (by omega) hW
  have hP' : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hYpow : 4 * W * (P : ℝ) ^ (7 / 12 + δ / 2 : ℝ) ≤ Y := by
    calc
      _ ≤ (P : ℝ) ^ (δ / 2) * P ^ (7 / 12 + δ / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hsl (by positivity)
      _ = (P : ℝ) ^ (7 / 12 + δ : ℝ) := by rw [← Real.rpow_add hP']; congr 1; ring
      _ ≤ _ := hY
  have hxy : (X P : ℝ) ^ (7 / 12 + δ / 2 : ℝ) ≤ y := by
    calc
      _ ≤ (P : ℝ) ^ (7 / 12 + δ / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hXP) (by positivity)
      _ ≤ (y : ℝ) := by
        have hu : (Y : ℝ) ≤ 4 * W * y := by exact_mod_cast hceil
        exact le_of_mul_le_mul_left (hYpow.trans hu) (by positivity)
  have hyX : y ≤ X P := by
    have hyW : W * y ≤ P := by nlinarith
    have := (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by simpa [Nat.mul_comm] using hyW)
    dsimp [X]
    omega
  let S := clusterParameters W (fun i ↦ c + b i) (X P) y
  have hmem (t : ℕ) (ht : t ∈ S) := (Finset.mem_filter.mp ht).1
  have hb₁ (t : ℕ) (ht : t ∈ S) : X P ≤ t := (mem_Icc.mp (hmem t ht)).1
  have hb₂ (t : ℕ) (ht : t ∈ S) : t ≤ X P + y := (mem_Icc.mp (hmem t ht)).2
  have hpdiv := Nat.mul_div_le P W
  have hprem := Nat.mod_add_div P W
  have hpr := Nat.mod_lt P (by omega : 0 < W)
  have hcard : S.card ≤ k * (classPairStarts m a P (P + Y) (H + 1)).card := by
    have h₁ (t : ℕ) (ht : t ∈ S) : P ≤ W * t + c := by
      have h := Nat.mul_le_mul_left W (hb₁ t ht)
      dsimp [X] at h
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    have h₂ (t : ℕ) (ht : t ∈ S) : W * t + c + H ≤ P + Y := by
      have h := Nat.mul_le_mul_left W (hb₂ t ht)
      dsimp [X] at h
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
      have hf : 2 * (W * y) ≤ Y := by simpa only [Nat.mul_assoc] using hfloor
      omega
    have h₃ (t : ℕ) (ht : t ∈ S) := hmask t (hX₂.trans (hb₁ t ht))
    have h₄ (t : ℕ) (ht : t ∈ S) : ∃ i j, b i < b j ∧ (W * t + c + b i).Prime ∧
        (W * t + c + b j).Prime := by
      obtain ⟨i, j, hij, hi, hj⟩ := (mem_filter.mp ht).2
      exact ⟨i, j, Nat.lt_of_add_lt_add_left hij, by simpa [Nat.add_assoc] using hi,
        by simpa [Nat.add_assoc] using hj⟩
    apply (card_le_mul_classPairStarts S b hP (by omega) hH h₁ h₂ h₃ h₄).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    obtain ⟨hpq, i, hi, hq, hgap, hrest⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpq, i, hi, hq, by omega, hrest⟩
  have hcount := hc' y hxy hyX
  have hlogX : 0 < log (X P) := Real.log_pos (by exact_mod_cast (show 1 < X P from hX₂))
  have hlogP : 0 < log P := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlog : (log (X P)) ^ k ≤ (log P) ^ k := by
    gcongr
  have hsreal : (S.card : ℝ) ≤ (k : ℝ) * (classPairStarts m a P (P + Y) (H + 1)).card :=
    by exact_mod_cast hcard
  have hnum : A * y ≤ (S.card : ℝ) * (log P) ^ k :=
    ((div_le_iff₀ (pow_pos hlogX _)).mp hcount).trans
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  apply (div_le_iff₀ (pow_pos hlogP k)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hscale : A * Y ≤ A * (4 * W * y) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hceil) hA.le
  have hnum' := hnum.trans (mul_le_mul_of_nonneg_right hsreal (pow_nonneg hlogP.le k))
  calc
    _ ≤ A * (4 * W * y) := hscale
    _ = (4 * W) * (A * y) := by ring
    _ ≤ (4 * W) * (((k : ℝ) * (classPairStarts m a P (P + Y) (H + 1)).card) * (log P) ^ k) :=
      mul_le_mul_of_nonneg_left hnum' (by positivity)
    _ = _ := by ring

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.localPairLowerBound_of_shortIntervalClusterCounts
