/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstantPNT.LeastNonresidue

/-!
# The least nonresidue inside a fixed residue class

Fix a modulus `m` divisible by `4` and a reduced class `c` modulo `m` on which `2` and the first
`N` odd primes are squares, and suppose no later odd prime divides `m`. Within that class the
least nonresidue is the prime of index `N + 1 + k` with relative frequency `2⁻⁽ᵏ⁺¹⁾`, by the
independent sign law `hasPrimeDensity_signs`. The transfer of discrete laws then gives the
proportion of the class whose least nonresidue lies in any set of primes
(`tendsto_leastNonresidue_class`), and in particular the binary tail `{2ᴺρ}` for the class
`3` modulo `4` (`tendsto_leastNonresidue_class_binaryTail`).

For the modulus `Q_N = 8 r₁ ⋯ r_N` built from `8` and the first `N` odd primes, quadratic
reciprocity and the supplementary law decide from the class `c` alone whether `2, r₁, …, r_N` are
squares (`isSquare_iff_of_mod_eq`). The classes on which they all are, the unresolved classes
(`IsUnresolvedClass`), therefore satisfy the hypotheses above
(`tendsto_predictionModulus_binaryTail`). Their primes have density `2⁻⁽ᴺ⁺¹⁾`, so the unresolved
classes are a proportion `2⁻⁽ᴺ⁺¹⁾` of the reduced classes.

**Optimal prediction from `P mod Q_N`.** On the other reduced classes the first nonsquare among
`2, r₁, …, r_N` is the least nonresidue, so a rule using the class can be exact there. On each
unresolved class a rule gives one answer, wrong on a proportion `{2ᴺρ}` or `1 - {2ᴺρ}` of it.
Hence every rule misclassifies eventually more than any `b < 2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})` of the
eligible primes (`eventually_lt_disagreement`), with no limit assumed, and the rule answering
whether `min(ℓ(P), r_(N+1))` is `3` modulo `4` has exactly that limiting error
(`tendsto_disagreement_optimalRule`).

## Main definitions

* `RokickiConstant.PNT.predictionModulus N`: the modulus `8 r₁ ⋯ r_N`.
* `RokickiConstant.PNT.IsUnresolvedClass N c`: `c` is a reduced class modulo `8 r₁ ⋯ r_N` on
  which `2, r₁, …, r_N` are all squares.
* `RokickiConstant.PNT.optimalError N`: `2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})`.
* `RokickiConstant.PNT.optimalRule N c`: the rule attaining it, in terms of the class `c`.

## Main statements

* `RokickiConstant.PNT.isSquare_iff_of_mod_eq`: the sign of an odd prime `r ∣ m` at the primes of
  a class modulo `m`, for `4 ∣ m`.
* `RokickiConstant.PNT.tendsto_leastNonresidue_class`: the law of the least nonresidue inside a
  fixed class.
* `RokickiConstant.PNT.tendsto_predictionModulus_binaryTail`: on each unresolved class modulo
  `8 r₁ ⋯ r_N`, the proportion of least nonresidues congruent to `3` modulo `4` tends to
  `{2ᴺρ}`.
* `RokickiConstant.PNT.eventually_lt_disagreement`: no rule using `P mod Q_N` has error below
  `optimalError N`, even along a subsequence.
* `RokickiConstant.PNT.optimalRule_mod_iff`: the optimal rule answers whether
  `min(ℓ(P), r_(N+1)) ≡ 3 (mod 4)`.
* `RokickiConstant.PNT.tendsto_disagreement_optimalRule`: its limiting error is `optimalError N`.

## Tags

least quadratic nonresidue, quadratic reciprocity, residue class, natural density
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset Real

namespace RokickiConstant.PNT

/-- A positive density forces infinitely many, and eventually some, primes below the cutoff. -/
theorem HasPrimeDensity.eventually_primeCount_ne_zero {P : ℕ → Prop} {c : ℝ}
    (h : HasPrimeDensity P c) (hc : 0 < c) : ∀ᶠ X in atTop, (primeCount P X : ℝ) ≠ 0 := by
  filter_upwards [h.eventually (lt_mem_nhds hc)] with X hX h0
  rw [h0, zero_mul, zero_div] at hX
  exact lt_irrefl _ hX

/-- **The sign of a prime dividing the modulus is constant on a class.** For `4 ∣ m`, an odd
prime `r ∣ m` is a square modulo a prime `p ≡ c (mod m)` other than `r` exactly when `c` is a
square modulo `r`, unless `c` and `r` are both `3` modulo `4`. -/
theorem isSquare_iff_of_mod_eq {m c r p : ℕ} (hm4 : 4 ∣ m) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrm : r ∣ m) (hp : p.Prime) (hp2 : p ≠ 2) (hpr : p ≠ r) (hpc : p % m = c) :
    IsSquare (r : ZMod p) ↔ (IsSquare (c : ZMod r) ↔ ¬(c % 4 = 3 ∧ r % 4 = 3)) := by
  have h4 : p % 4 = c % 4 := by rw [← hpc, Nat.mod_mod_of_dvd p hm4]
  have hcast : (p : ZMod r) = c :=
    (ZMod.natCast_eq_natCast_iff' p c r).mpr (by rw [← hpc, Nat.mod_mod_of_dvd p hrm])
  rw [isSquare_prime_iff hp hr hp2 hr2 hpr, hcast, h4]

section Class

variable {m c N : ℕ}

/-- The primes below `X` in the class `c` modulo `m`. -/
private noncomputable def classPrimes (m c X : ℕ) : Finset ℕ := by
  classical
  exact {p ∈ range X | p.Prime ∧ p % m = c}

private theorem primeCount_class_eq_card_filter (B : ℕ → Prop) [DecidablePred B] (X : ℕ) :
    primeCount (fun p ↦ p % m = c ∧ B p) X = #((classPrimes m c X).filter B) := by
  classical
  unfold primeCount classPrimes
  congr 1
  ext p
  simp [and_assoc]

/-- On a class where `2` and the first `N` odd primes are squares, the least nonresidue has index
beyond `N`. -/
private theorem lt_leastNonresidueIndex {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : ∀ i ≤ N, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p)) :
    N < leastNonresidueIndex p := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  exact ((leastNonresidueIndex_eq_iff hp2 _).mp rfl).2 (hsq _ (not_lt.mp h))

variable (hm4 : 4 ∣ m) (hc : c < m) (hcop : c.Coprime m)
  (hm : ∀ k, N ≤ k → ¬oddPrime k ∣ m)
  (hsq : ∀ p, p.Prime → p % m = c → ∀ i ≤ N, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p))
include hm4 hc hcop hm hsq

omit hc hm hsq in
private theorem ne_two_of_mod_eq {p : ℕ} (hpc : p % m = c) : p ≠ 2 := by
  rintro rfl
  have hm2 : 2 ∣ m := dvd_trans (by norm_num) hm4
  have h2 : 2 ∣ Nat.gcd c m :=
    Nat.dvd_gcd (by rw [← hpc]; exact (Nat.dvd_mod_iff hm2).mpr dvd_rfl) hm2
  rw [hcop.gcd_eq_one] at h2
  omega

/-- Within the class, the least nonresidue is the prime of index `N + 1 + n` with relative
density `2⁻⁽ⁿ⁺¹⁾`. -/
private theorem hasPrimeDensity_class_index (n : ℕ) :
    HasPrimeDensity (fun p ↦ p % m = c ∧ leastNonresidueIndex p = n + N + 1)
      (1 / (m.totient * 2 ^ (n + 1))) := by
  classical
  set S : Finset ℕ := (range (n + 1)).image fun k ↦ oddPrime (k + N)
  have hinj : Function.Injective fun k ↦ oddPrime (k + N) :=
    oddPrime_strictMono.injective.comp (add_left_injective N)
  have hcard : #S = n + 1 := by rw [card_image_of_injective _ hinj, card_range]
  have hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ m := by
    intro s hs
    obtain ⟨k, -, rfl⟩ := mem_image.mp hs
    have h3 : 3 ≤ oddPrime (k + N) := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le _)
    exact ⟨prime_oddPrime _, by omega, hm _ (by omega)⟩
  have h := hasPrimeDensity_signs S (· ≠ oddPrime (n + N)) m c hm4 hc hcop hS
  rw [hcard] at h
  refine h.congr_finite ∅ fun p hp _ ↦ and_congr_right fun hpc ↦ ?_
  have hp2 := ne_two_of_mod_eq hm4 hcop hpc
  have : Fact p.Prime := ⟨hp⟩
  rw [leastNonresidueIndex_eq_iff hp2]
  simp only [S, mem_image, mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    hinj.ne_iff]
  have hsq' := hsq p hp hpc
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases le_or_gt i N with hiN | hiN
      · exact hsq' i hiN
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + N + 1 := ⟨i - N - 1, by omega⟩
        exact (h k (by omega)).mpr (by omega)
    · exact fun h' ↦ (h n (by omega)).mp h' rfl
  · rintro ⟨h₁, h₂⟩ k hk
    rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hk | rfl
    · exact ⟨fun _ ↦ hk.ne, fun _ ↦ h₁ (k + N + 1) (by omega)⟩
    · exact ⟨fun h ↦ absurd h h₂, fun h ↦ absurd rfl h⟩

/-- **The law of the least nonresidue inside a fixed class.** Let `4 ∣ m` and let `c` be a reduced
class modulo `m` on whose primes `2` and the first `N` odd primes are squares, no later odd prime
dividing `m`. Among the primes `p ≡ c (mod m)`, the proportion whose least nonresidue satisfies `B`
tends to the sum of `2⁻⁽ᵏ⁺¹⁾` over those `k` for which the prime of index `N + 1 + k` satisfies
`B`. -/
theorem tendsto_leastNonresidue_class (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % m = c ∧ B (leastNonresidue p)) X : ℝ) /
      primeCount (· % m = c) X) atTop
      (𝓝 (∑' k, if B (Nat.nth Nat.Prime (k + N + 1)) then ((1 : ℝ) / 2) ^ (k + 1) else 0)) := by
  classical
  have hclass := hasPrimeDensity_mod (by omega) hcop hc
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpop (X : ℕ) : primeCount (· % m = c) X = #(classPrimes m c X) := by
    simpa using primeCount_class_eq_card_filter (m := m) (c := c) (fun _ ↦ True) X
  set f : ℕ → ℕ := fun p ↦ leastNonresidueIndex p - (N + 1)
  -- On the primes of the class, the statistic determines the index of the least nonresidue.
  have hf {p : ℕ} (hp : p.Prime) (hpc : p % m = c) : leastNonresidueIndex p = f p + N + 1 := by
    have := lt_leastNonresidueIndex hp (ne_two_of_mod_eq hm4 hcop hpc) (hsq p hp hpc)
    simp only [f]; omega
  have hatom (n : ℕ) : Tendsto (fun X ↦ (#((classPrimes m c X).filter (f · = n)) : ℝ) /
      #(classPrimes m c X)) atTop (𝓝 ((1 / 2) ^ (n + 1))) := by
    have h := (hasPrimeDensity_class_index hm4 hc hcop hm hsq n).tendsto_div hclass
      (by positivity)
    have hval : 1 / (m.totient * 2 ^ (n + 1) : ℝ) / (1 / m.totient) = (1 / 2) ^ (n + 1) := by
      rw [one_div_pow]
      field_simp
    rw [hval] at h
    refine h.congr fun X ↦ ?_
    rw [← hpop, ← primeCount_class_eq_card_filter]
    congr 2
    exact primeCount_congr (fun p hp ↦ and_congr_right fun hpc ↦ by
      rw [hf hp hpc]; omega) X
  have hne : ∀ᶠ X in atTop, (classPrimes m c X).Nonempty := by
    filter_upwards [hclass.eventually_primeCount_ne_zero (by positivity)] with X hX
    rw [hpop] at hX
    exact card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hX))
  have h := tendsto_card_filter_div_card_of_atoms (classPrimes m c) f
    (by
      convert hasSum_geometric_two' 1 using 1
      ext n
      rw [pow_succ, one_div_pow]
      ring)
    (fun n ↦ by positivity) hne hatom fun n ↦ B (Nat.nth Nat.Prime (n + N + 1))
  refine h.congr fun X ↦ ?_
  rw [← hpop, ← primeCount_class_eq_card_filter]
  congr 2
  refine primeCount_congr (fun p hp ↦ and_congr_right fun hpc ↦ ?_) X
  have : Fact p.Prime := ⟨hp⟩
  rw [← nth_leastNonresidueIndex (ne_two_of_mod_eq hm4 hcop hpc), hf hp hpc]

/-- Inside a fixed class as in `tendsto_leastNonresidue_class`, the proportion of least
nonresidues congruent to `3` modulo `4` tends to the binary tail `{2ᴺρ}`. -/
theorem tendsto_leastNonresidue_class_binaryTail :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % m = c ∧ leastNonresidue p % 4 = 3) X : ℝ) /
      primeCount (· % m = c) X) atTop (𝓝 (binaryTail rokickiDigit N)) := by
  convert tendsto_leastNonresidue_class hm4 hc hcop hm hsq (· % 4 = 3) using 2
  refine tsum_congr fun k ↦ ?_
  rw [rokickiDigit, show N + k + 1 = k + N + 1 by ring]
  split_ifs <;> simp

end Class

section Weights

private theorem hasSum_half_pow_succ : HasSum (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
  convert hasSum_geometric_two' 1 using 1
  ext n
  rw [pow_succ, one_div_pow]
  ring

/-- The weighted count `∑ₖ 2⁻⁽ᵏ⁺¹⁾` of the indices `k` at which `C` holds converges. -/
private theorem summable_ite_half_pow (C : ℕ → Prop) [DecidablePred C] :
    Summable fun k ↦ if C k then ((1 : ℝ) / 2) ^ (k + 1) else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> simp) hasSum_half_pow_succ.summable

/-- The weights of the indices where `C` fails are the complement of those where it holds. -/
theorem tsum_ite_not_half_pow (C : ℕ → Prop) [DecidablePred C] :
    (∑' k, if ¬C k then ((1 : ℝ) / 2) ^ (k + 1) else 0) =
      1 - ∑' k, if C k then ((1 : ℝ) / 2) ^ (k + 1) else 0 := by
  have h := hasSum_half_pow_succ.summable.tsum_sub (summable_ite_half_pow C)
  rw [hasSum_half_pow_succ.tsum_eq] at h
  rw [← h]
  exact tsum_congr fun k ↦ by split_ifs <;> simp

/-- The primes of index at most `N` are `2` and the first `N` odd primes. -/
private theorem forall_le_nth_prime_iff {Q : ℕ → Prop} (N : ℕ) :
    (∀ i ≤ N, Q (Nat.nth Nat.Prime i)) ↔ Q 2 ∧ ∀ k < N, Q (oddPrime k) := by
  simp only [← Nat.lt_succ_iff]
  rw [Nat.forall_lt_succ_left, Nat.nth_prime_zero_eq_two]
  rfl

/-- The weights of the indices `k` whose prime of index `N + 1 + k` is `3` modulo `4` give the
binary tail `{2ᴺρ}`. -/
theorem tsum_ite_mod_four_eq_binaryTail (N : ℕ) :
    (∑' k, if Nat.nth Nat.Prime (k + N + 1) % 4 = 3 then ((1 : ℝ) / 2) ^ (k + 1) else 0) =
      binaryTail rokickiDigit N := by
  refine tsum_congr fun k ↦ ?_
  rw [rokickiDigit, show N + k + 1 = k + N + 1 by ring]
  split_ifs <;> simp

/-- The binary tail `{2ᴺρ}` exceeds `1 / 2` exactly when the next odd prime is `3` modulo `4`. -/
theorem half_lt_binaryTail_iff (N : ℕ) :
    1 / 2 < binaryTail rokickiDigit N ↔ oddPrime N % 4 = 3 := by
  have h := binaryTail_succ rokickiDigit_le_one N
  have hI := binaryTail_rokickiDigit_mem_Ioo (N + 1)
  rw [h] at hI
  have hd : (rokickiDigit N : ℝ) = if oddPrime N % 4 = 3 then 1 else 0 := by
    rw [rokickiDigit, ← oddPrime]; split_ifs <;> simp
  rw [hd] at hI
  obtain ⟨h₀, h₁⟩ := hI
  split_ifs at h₀ h₁ with h3
  · exact ⟨fun _ ↦ h3, fun _ ↦ by linarith⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ absurd h h3⟩

end Weights

section PredictionModulus

/-- The modulus `Q_N = 8 r₁ ⋯ r_N` built from `8` and the first `N` odd primes. -/
noncomputable def predictionModulus (N : ℕ) : ℕ := 8 * ∏ k ∈ range N, oddPrime k

/-- On the class `c` modulo `8 r₁ ⋯ r_N`, the predicted answer to whether the `i`-th prime is a
square: for `i = 0` by the supplementary law, and for the odd prime `rₖ₊₁` by quadratic
reciprocity. It is the actual answer for `i ≤ N` (`classSign_iff`). -/
def classSign (c : ℕ) : ℕ → Prop
  | 0 => c % 8 = 1 ∨ c % 8 = 7
  | k + 1 => IsSquare (c : ZMod (oddPrime k)) ↔ ¬(c % 4 = 3 ∧ oddPrime k % 4 = 3)

/-- The class `c` modulo `8 r₁ ⋯ r_N` is reduced and `2, r₁, …, r_N` are squares modulo each of its
primes. By the supplementary law and quadratic reciprocity this is a condition on `c` alone. -/
def IsUnresolvedClass (N c : ℕ) : Prop :=
  c < predictionModulus N ∧ c.Coprime (predictionModulus N) ∧ ∀ i ≤ N, classSign c i

theorem predictionModulus_pos (N : ℕ) : 0 < predictionModulus N :=
  Nat.mul_pos (by norm_num) (prod_pos fun k _ ↦ oddPrime_pos k)

theorem four_dvd_predictionModulus (N : ℕ) : 4 ∣ predictionModulus N :=
  dvd_mul_of_dvd_left (by norm_num) _

theorem two_dvd_predictionModulus (N : ℕ) : 2 ∣ predictionModulus N :=
  dvd_trans (by norm_num) (four_dvd_predictionModulus N)

theorem oddPrime_dvd_predictionModulus {N k : ℕ} (hk : k < N) :
    oddPrime k ∣ predictionModulus N :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_range.mpr hk)) 8

/-- The primes dividing `8 r₁ ⋯ r_N` are `2` and `r₁, …, r_N`. -/
theorem prime_dvd_predictionModulus {N p : ℕ} (hp : p.Prime) (h : p ∣ predictionModulus N) :
    p = 2 ∨ ∃ k < N, p = oddPrime k := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h8 | hprod
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 3) (by norm_num; exact h8)))
  · obtain ⟨j, hj, hdvd⟩ := hp.prime.exists_mem_finset_dvd hprod
    exact Or.inr ⟨j, mem_range.mp hj, (Nat.prime_dvd_prime_iff_eq hp (prime_oddPrime j)).mp hdvd⟩

theorem oddPrime_dvd_predictionModulus_iff {N k : ℕ} :
    oddPrime k ∣ predictionModulus N ↔ k < N := by
  refine ⟨fun h ↦ ?_, oddPrime_dvd_predictionModulus⟩
  have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
  rcases prime_dvd_predictionModulus (prime_oddPrime k) h with h2 | ⟨j, hj, hjk⟩
  · omega
  · rwa [oddPrime_strictMono.injective hjk]

/-- The primes dividing `8 r₁ ⋯ r_N`, at which the class of a prime does not decide its signs. -/
noncomputable def predictionExceptions (N : ℕ) : Finset ℕ := insert 2 ((range N).image oddPrime)

theorem not_dvd_predictionModulus {N p : ℕ} (hp : p.Prime) (hpE : p ∉ predictionExceptions N) :
    ¬p ∣ predictionModulus N := by
  intro h
  apply hpE
  rcases prime_dvd_predictionModulus hp h with rfl | ⟨k, hk, rfl⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hk))

/-- **The class decides the signs.** For a prime `p` not dividing `8 r₁ ⋯ r_N` and `i ≤ N`, the
predicted sign of the `i`-th prime on the class of `p` is the actual one. -/
theorem classSign_iff {N p i : ℕ} (hp : p.Prime) (hpQ : ¬p ∣ predictionModulus N) (hi : i ≤ N) :
    classSign (p % predictionModulus N) i ↔ IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpQ (two_dvd_predictionModulus N)
  rcases i with _ | k
  · rw [classSign, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp2,
      predictionModulus, Nat.mod_mul_right_mod]
  · have hk : k < N := by omega
    have hdvd := oddPrime_dvd_predictionModulus hk
    have hpr : p ≠ oddPrime k := by rintro rfl; exact hpQ hdvd
    have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
    rw [classSign, ← oddPrime, isSquare_iff_of_mod_eq (four_dvd_predictionModulus N)
      (prime_oddPrime k) (by omega) hdvd hp hp2 hpr rfl]

theorem coprime_mod_predictionModulus {N p : ℕ} (hp : p.Prime) (hpQ : ¬p ∣ predictionModulus N) :
    (p % predictionModulus N).Coprime (predictionModulus N) := by
  change Nat.gcd _ _ = 1
  rw [← Nat.gcd_rec]
  exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpQ)

theorem not_dvd_of_isUnresolvedClass {N p : ℕ} (hp : p.Prime)
    (hc : IsUnresolvedClass N (p % predictionModulus N)) : ¬p ∣ predictionModulus N := by
  intro h
  have h2 : p ∣ Nat.gcd (p % predictionModulus N) (predictionModulus N) :=
    Nat.dvd_gcd ((Nat.dvd_mod_iff h).mpr dvd_rfl) h
  rw [hc.2.1.gcd_eq_one] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

/-- A prime not dividing `8 r₁ ⋯ r_N` lies in an unresolved class exactly when `2, r₁, …, r_N` are
all squares modulo it. -/
theorem isUnresolvedClass_mod_iff {N p : ℕ} (hp : p.Prime) (hpQ : ¬p ∣ predictionModulus N) :
    IsUnresolvedClass N (p % predictionModulus N) ↔
      ∀ i ≤ N, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p) := by
  rw [IsUnresolvedClass, and_iff_right (Nat.mod_lt _ (predictionModulus_pos N)),
    and_iff_right (coprime_mod_predictionModulus hp hpQ)]
  exact forall₂_congr fun i hi ↦ classSign_iff hp hpQ hi

/-- **The conditional law on an unresolved class modulo `8 r₁ ⋯ r_N`.** For every unresolved
class `c`, the proportion of the primes `p ≡ c` whose least nonresidue satisfies `B` tends to the
sum of `2⁻⁽ᵏ⁺¹⁾` over the `k` for which `r_(N+1+k)` satisfies `B`. -/
theorem tendsto_leastNonresidue_unresolvedClass {N c : ℕ} (hc : IsUnresolvedClass N c)
    (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % predictionModulus N = c ∧
      B (leastNonresidue p)) X : ℝ) / primeCount (· % predictionModulus N = c) X) atTop
      (𝓝 (∑' k, if B (Nat.nth Nat.Prime (k + N + 1)) then ((1 : ℝ) / 2) ^ (k + 1) else 0)) := by
  refine tendsto_leastNonresidue_class (four_dvd_predictionModulus N) hc.1 hc.2.1
    (fun k hk ↦ by rw [oddPrime_dvd_predictionModulus_iff]; omega) ?_ B
  rintro p hp rfl
  exact (isUnresolvedClass_mod_iff hp (not_dvd_of_isUnresolvedClass hp hc)).mp hc

/-- On each unresolved class modulo `8 r₁ ⋯ r_N`, the proportion of the primes whose least
nonresidue is congruent to `3` modulo `4` tends to the binary tail `{2ᴺρ}`. -/
theorem tendsto_predictionModulus_binaryTail {N c : ℕ} (hc : IsUnresolvedClass N c) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ p % predictionModulus N = c ∧
      leastNonresidue p % 4 = 3) X : ℝ) / primeCount (· % predictionModulus N = c) X) atTop
      (𝓝 (binaryTail rokickiDigit N)) := by
  rw [← tsum_ite_mod_four_eq_binaryTail]
  exact tendsto_leastNonresidue_unresolvedClass hc (· % 4 = 3)

end PredictionModulus

section Optimal

/-- A ratio law over a population with a positive density gives a density. -/
theorem HasPrimeDensity.of_tendsto_div {P Q : ℕ → Prop} {a b : ℝ} (hQ : HasPrimeDensity Q b)
    (hb : 0 < b) (h : Tendsto (fun X ↦ (primeCount P X : ℝ) / primeCount Q X) atTop (𝓝 a)) :
    HasPrimeDensity P (a * b) := by
  refine (h.mul hQ).congr' ?_
  filter_upwards [hQ.eventually_primeCount_ne_zero hb] with X hX
  field_simp

/-- The odd primes for which `2` is a square have relative density `1 / 2`. -/
theorem hasPrimeDensity_eligible :
    HasPrimeDensity (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) (1 / 2) := by
  classical
  have h8 (j : ℕ) (hj : j = 1 ∨ j = 7) : HasPrimeDensity (· % 8 = j) (1 / 4) := by
    have h := hasPrimeDensity_mod (q := 8) (a := j) (by norm_num)
      (by rcases hj with rfl | rfl <;> decide) (by omega)
    rwa [show Nat.totient 8 = 4 by decide, Nat.cast_ofNat] at h
  have h := HasPrimeDensity.sum (P := fun p ↦ p % 8 = 1 ∨ p % 8 = 7) {1, 7}
    (fun j hj ↦ h8 j (by simp only [mem_insert, mem_singleton] at hj; omega))
    (fun p _ j _ k _ hj hk ↦ hj.symm.trans hk) (fun p _ ↦ by simp)
  rw [sum_const, card_pair (by norm_num), nsmul_eq_mul] at h
  norm_num at h
  refine h.congr_finite {2} fun p hp hp2 ↦ ?_
  simp only [mem_singleton] at hp2
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_le_leastNonresidue hp2
  have hl := leastNonresidue_eq_nth_iff hp2 0
  rw [Nat.nth_prime_zero_eq_two, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hp2] at hl
  have := hp.two_le
  simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, true_and] at hl
  constructor
  · intro h'; refine ⟨by omega, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (hl.mp h2.symm) (not_not.mpr h')
  · rintro ⟨-, h'⟩
    by_contra hn
    exact h'.ne' (hl.mpr hn)

/-- The density, relative to all primes, of the primes in the unresolved classes. -/
private theorem card_unresolved_div_totient (N : ℕ) [DecidablePred (IsUnresolvedClass N)] :
    (#((range (predictionModulus N)).filter (IsUnresolvedClass N)) : ℝ) /
      (predictionModulus N).totient = (1 / 2) ^ (N + 1) := by
  classical
  set Q := predictionModulus N
  set U := (range Q).filter (IsUnresolvedClass N)
  set S : Finset ℕ := (range N).image oddPrime
  have hcard : #S = N := by rw [card_image_of_injective _ oddPrime_strictMono.injective, card_range]
  have hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ 8 := by
    intro s hs
    obtain ⟨k, -, rfl⟩ := mem_image.mp hs
    have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
    refine ⟨prime_oddPrime k, by omega, fun hdvd ↦ ?_⟩
    have := (Nat.prime_dvd_prime_iff_eq (prime_oddPrime k) Nat.prime_two).mp
      ((prime_oddPrime k).dvd_of_dvd_pow (n := 3) (by norm_num; exact hdvd))
    omega
  -- The density of the primes with `2, r₁, …, r_N` all squares, by the sign law.
  have hR := HasPrimeDensity.sum (P := fun p ↦ (p % 8 = 1 ∨ p % 8 = 7) ∧
      ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ True)) {1, 7}
    (fun j hj ↦ hasPrimeDensity_signs S (fun _ ↦ True) 8 j (by norm_num)
      (by simp only [mem_insert, mem_singleton] at hj; omega)
      (by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> decide) hS)
    (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1)
    (fun p _ ↦ by simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto)
  rw [sum_const, card_pair (by norm_num), nsmul_eq_mul, show Nat.totient 8 = 4 by decide,
    hcard] at hR
  -- The same density as a sum over the unresolved classes.
  have hU := HasPrimeDensity.sum (P := fun p ↦ ∃ c ∈ U, p % Q = c) U
    (fun c hc ↦ hasPrimeDensity_mod (predictionModulus_pos N) (mem_filter.mp hc).2.2.1
      (mem_range.mp (mem_filter.mp hc).1))
    (fun p _ j _ k _ hj hk ↦ hj.symm.trans hk) (fun p _ ↦ Iff.rfl)
  rw [sum_const, nsmul_eq_mul] at hU
  have hR' := hR.congr_finite (Q := fun p ↦ ∃ c ∈ U, p % predictionModulus N = c)
    (predictionExceptions N) fun p hp hpE ↦ by
    have hpQ := not_dvd_predictionModulus hp hpE
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hpE (h ▸ mem_insert_self _ _)
    have hmem : (∃ c ∈ U, p % predictionModulus N = c) ↔
        IsUnresolvedClass N (p % predictionModulus N) :=
      ⟨fun ⟨_, hc, h⟩ ↦ h ▸ (mem_filter.mp hc).2, fun h ↦ ⟨_, mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (predictionModulus_pos N)), h⟩, rfl⟩⟩
    rw [hmem, isUnresolvedClass_mod_iff hp hpQ,
      forall_le_nth_prime_iff (Q := fun q ↦ IsSquare ((q : ℕ) : ZMod p)) N, Nat.cast_ofNat,
      ZMod.exists_sq_eq_two_iff hp2]
    simp only [S, mem_image, mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      iff_true]
  have := tendsto_nhds_unique hR' hU
  rw [div_eq_mul_one_div]
  rw [← this]
  rw [pow_succ, one_div_pow]
  field_simp
  ring

/-- The weights of the `k` for which `r_(N+1+k) ≡ 3 (mod 4)` agrees or disagrees with a fixed
answer `a`: the tail `{2ᴺρ}` or its complement. -/
private theorem tsum_ite_iff_not_mod_four (N : ℕ) (a : Prop) [Decidable a] :
    (∑' k, if (a ↔ ¬Nat.nth Nat.Prime (k + N + 1) % 4 = 3) then ((1 : ℝ) / 2) ^ (k + 1) else 0) =
      if a then 1 - binaryTail rokickiDigit N else binaryTail rokickiDigit N := by
  rw [← tsum_ite_mod_four_eq_binaryTail, ← tsum_ite_not_half_pow]
  split_ifs with ha <;> refine tsum_congr fun k ↦ ?_ <;> split_ifs <;> first | rfl | tauto

/-- **The minimum limiting error.** `2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})`, the distance from `ρ` to the
nearest multiple of `2⁻ᴺ`. -/
noncomputable def optimalError (N : ℕ) : ℝ :=
  (1 / 2) ^ N * min (binaryTail rokickiDigit N) (1 - binaryTail rokickiDigit N)

/-- On an unresolved class, `2` and the first `N` odd primes are squares, so the least
nonresidue exceeds `2`. -/
private theorem two_lt_leastNonresidue_of_isUnresolvedClass {N p : ℕ} (hp : p.Prime)
    (hc : IsUnresolvedClass N (p % predictionModulus N)) : 2 < p ∧ 2 < leastNonresidue p := by
  have hpQ := not_dvd_of_isUnresolvedClass hp hc
  have hsq := (isUnresolvedClass_mod_iff hp hpQ).mp hc
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpQ (two_dvd_predictionModulus N)
  refine ⟨by have := hp.two_le; omega, ?_⟩
  rcases (two_le_leastNonresidue hp2).lt_or_eq with h | h
  · exact h
  · have h' := ((leastNonresidue_eq_nth_iff hp2 0).mp (by rw [Nat.nth_prime_zero_eq_two, h])).2
    exact absurd (hsq 0 (Nat.zero_le N)) h'

/-- **No rule using `P mod 8 r₁ ⋯ r_N` beats the minimum error.** For every rule `G` applied to the
class of `P` modulo `8 r₁ ⋯ r_N`, and every `b` below `2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})`, eventually more
than the fraction `b` of the eligible primes are misclassified: the rule's answer disagrees with
whether the least nonresidue is `3` modulo `4`. No limit is assumed to exist. -/
theorem eventually_lt_disagreement (N : ℕ) (G : ℕ → Prop) {b : ℝ} (hb : b < optimalError N) :
    ∀ᶠ X in atTop, b < (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (G (p % predictionModulus N) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X := by
  classical
  have hU := card_unresolved_div_totient N
  set Q := predictionModulus N
  set U := (range Q).filter (IsUnresolvedClass N)
  set E := binaryTail rokickiDigit N
  have hclass (c : ℕ) (hc : c ∈ U) : HasPrimeDensity
      (fun p ↦ p % Q = c ∧ (G c ↔ ¬leastNonresidue p % 4 = 3))
      ((if G c then 1 - E else E) * (1 / Q.totient)) := by
    have hcU := (mem_filter.mp hc).2
    have h := tendsto_leastNonresidue_unresolvedClass hcU fun r ↦ G c ↔ ¬r % 4 = 3
    rw [tsum_ite_iff_not_mod_four] at h
    exact (hasPrimeDensity_mod (predictionModulus_pos N) hcU.2.1 hcU.1).of_tendsto_div
      (by have := Nat.totient_pos.mpr (predictionModulus_pos N); positivity) h
  have hL := HasPrimeDensity.sum
    (P := fun p ↦ ∃ c ∈ U, p % Q = c ∧ (G c ↔ ¬leastNonresidue p % 4 = 3)) U hclass
    (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1) (fun p _ ↦ Iff.rfl)
  have hge : optimalError N ≤
      (∑ c ∈ U, (if G c then 1 - E else E) * (1 / Q.totient)) / (1 / 2) := by
    have hmin : ∀ c ∈ U, min E (1 - E) * (1 / Q.totient) ≤
        (if G c then 1 - E else E) * (1 / Q.totient) := fun c _ ↦
      mul_le_mul_of_nonneg_right (by split_ifs <;> simp) (by positivity)
    have hsum := sum_le_sum hmin
    rw [sum_const, nsmul_eq_mul] at hsum
    calc optimalError N = (#U * (min E (1 - E) * (1 / Q.totient))) / (1 / 2) := by
          have : (#U : ℝ) * (min E (1 - E) * (1 / Q.totient)) / (1 / 2) =
              min E (1 - E) * ((#U : ℝ) / Q.totient) * 2 := by ring
          rw [this, hU, optimalError, pow_succ]
          ring
      _ ≤ _ := div_le_div_of_nonneg_right hsum (by norm_num)
  have hratio := hL.tendsto_div hasPrimeDensity_eligible (by norm_num)
  filter_upwards [hratio.eventually (lt_mem_nhds (hb.trans_le hge))] with X hX
  refine hX.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hle := primeCount_le_add (P := fun p ↦ ∃ c ∈ U, p % Q = c ∧
      (G c ↔ ¬leastNonresidue p % 4 = 3)) (Q := fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (G (p % predictionModulus N) ↔ ¬leastNonresidue p % 4 = 3)) ∅ (fun p hp _ ↦ by
    rintro ⟨c, hc, rfl, hw⟩
    exact ⟨(two_lt_leastNonresidue_of_isUnresolvedClass hp (mem_filter.mp hc).2).1,
      (two_lt_leastNonresidue_of_isUnresolvedClass hp (mem_filter.mp hc).2).2, hw⟩) X
  simp only [card_empty, add_zero] at hle
  exact_mod_cast hle

/-- The rule attaining the minimum, on the class `c` modulo `8 r₁ ⋯ r_N`: if one of
`2, r₁, …, r_N` is predicted to be a nonsquare, answer whether the first such prime is `3`
modulo `4`; otherwise answer whether the next odd prime `r_(N+1)` is. -/
def optimalRule (N c : ℕ) : Prop :=
  (∃ i ≤ N, ¬classSign c i ∧ (∀ j < i, classSign c j) ∧ Nat.nth Nat.Prime i % 4 = 3) ∨
    ((∀ i ≤ N, classSign c i) ∧ oddPrime N % 4 = 3)

/-- The least nonresidue of an odd prime has index beyond `N` exactly when `2` and the first `N`
odd primes are squares. -/
theorem lt_leastNonresidueIndex_iff {N p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    N < leastNonresidueIndex p ↔ ∀ i ≤ N, IsSquare ((Nat.nth Nat.Prime i : ℕ) : ZMod p) := by
  refine ⟨fun h i hi ↦ isSquare_of_lt_leastNonresidue (Nat.prime_nth_prime i).pos ?_,
    lt_leastNonresidueIndex (Fact.out) hp2⟩
  rw [← nth_leastNonresidueIndex hp2]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- On the primes not dividing `8 r₁ ⋯ r_N`, the optimal rule answers whether
`min(ℓ(P), r_(N+1))` is `3` modulo `4`. -/
theorem optimalRule_mod_iff {N p : ℕ} (hp : p.Prime) (hpQ : ¬p ∣ predictionModulus N) :
    optimalRule N (p % predictionModulus N) ↔ min (leastNonresidue p) (oddPrime N) % 4 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hpQ (two_dvd_predictionModulus N)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hfirst {i : ℕ} (hi : i ≤ N) : (¬classSign (p % predictionModulus N) i ∧
      ∀ j < i, classSign (p % predictionModulus N) j) ↔ leastNonresidueIndex p = i := by
    rw [leastNonresidueIndex_eq_iff hp2, classSign_iff hp hpQ hi, and_comm]
    exact and_congr_left' (forall₂_congr fun j hj ↦ classSign_iff hp hpQ (by omega))
  have hall : (∀ i ≤ N, classSign (p % predictionModulus N) i) ↔ N < leastNonresidueIndex p := by
    rw [lt_leastNonresidueIndex_iff hp2]
    exact forall₂_congr fun i hi ↦ classSign_iff hp hpQ hi
  rw [optimalRule, hall]
  have hex : (∃ i ≤ N, ¬classSign (p % predictionModulus N) i ∧
      (∀ j < i, classSign (p % predictionModulus N) j) ∧ Nat.nth Nat.Prime i % 4 = 3) ↔
      leastNonresidueIndex p ≤ N ∧ leastNonresidue p % 4 = 3 := by
    constructor
    · rintro ⟨i, hi, h₁, h₂, h₃⟩
      have := (hfirst hi).mp ⟨h₁, h₂⟩
      exact ⟨this ▸ hi, by rw [← nth_leastNonresidueIndex hp2, this]; exact h₃⟩
    · rintro ⟨hi, h₃⟩
      exact ⟨_, hi, ((hfirst hi).mpr rfl).1, ((hfirst hi).mpr rfl).2,
        by rw [nth_leastNonresidueIndex hp2]; exact h₃⟩
  rw [hex, ← nth_leastNonresidueIndex hp2, oddPrime]
  rcases le_or_gt (leastNonresidueIndex p) N with h | h
  · rw [min_eq_left (hmono.monotone (by omega))]
    simp only [h, true_and, not_lt.mpr h, false_and, or_false]
  · rw [min_eq_right (hmono.monotone (by omega))]
    simp only [not_le.mpr h, false_and, h, true_and, false_or]

/-- **The optimal rule attains the minimum.** The fraction of eligible primes misclassified by
`optimalRule` tends to `2⁻ᴺ min({2ᴺρ}, 1 - {2ᴺρ})`. -/
theorem tendsto_disagreement_optimalRule (N : ℕ) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (optimalRule N (p % predictionModulus N) ↔ ¬leastNonresidue p % 4 = 3)) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop (𝓝 (optimalError N)) := by
  classical
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set E := binaryTail rokickiDigit N
  -- The primes whose least nonresidue exceeds the `N`-th prime have density `2⁻⁽ᴺ⁺¹⁾`.
  have hthr : HasPrimeDensity (fun p ↦ 2 < p ∧ Nat.nth Nat.Prime N < leastNonresidue p)
      ((1 / 2) ^ (N + 1)) := by
    have h := tendsto_leastNonresidueIndex_mem (N < ·)
    have hv : (∑' t, if N < t then ((1 : ℝ) / 2) ^ (t + 1) else 0) = (1 / 2) ^ (N + 1) := by
      have hs := summable_ite_half_pow (N < ·)
      rw [← hs.sum_add_tsum_nat_add (N + 1), sum_eq_zero fun t ht ↦ by
        simp only [mem_range] at ht; simp [show ¬N < t by omega], zero_add,
        show ((1 : ℝ) / 2) ^ (N + 1) = (1 / 2) ^ (N + 1) * ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) by
          rw [hasSum_half_pow_succ.tsum_eq, mul_one], ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [show N < k + (N + 1) from by omega, ↓reduceIte]
      rw [← pow_add]
      ring_nf
    rw [hv] at h
    have h' := hasPrimeDensity_two_lt.of_tendsto_div one_pos h
    rw [mul_one] at h'
    refine h'.congr_finite ∅ fun p hp _ ↦ and_congr_right fun h2 ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    rw [← nth_leastNonresidueIndex (by omega)]
    exact hmono.lt_iff_lt.symm
  have hB := tendsto_leastNonresidue_threshold N fun r ↦ oddPrime N % 4 = 3 ↔ ¬r % 4 = 3
  rw [tsum_ite_iff_not_mod_four] at hB
  have hden := hthr.of_tendsto_div (by positivity) hB
  have hden' := hden.congr_finite (Q := fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (optimalRule N (p % predictionModulus N) ↔ ¬leastNonresidue p % 4 = 3))
    (predictionExceptions N) fun p hp hpE ↦ by
    have hpQ := not_dvd_predictionModulus hp hpE
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h ↦ hpE (h ▸ mem_insert_self _ _)
    rw [optimalRule_mod_iff hp hpQ, ← nth_leastNonresidueIndex hp2, oddPrime]
    have h2 : 2 < p := by have := hp.two_le; omega
    rcases le_or_gt (leastNonresidueIndex p) N with h | h
    · rw [min_eq_left (hmono.monotone (by omega))]
      have : ¬Nat.nth Nat.Prime N < Nat.nth Nat.Prime (leastNonresidueIndex p) :=
        not_lt.mpr (hmono.monotone h)
      simp only [this, false_and, and_false]
      tauto
    · rw [min_eq_right (hmono.monotone (by omega))]
      have h₁ : Nat.nth Nat.Prime N < Nat.nth Nat.Prime (leastNonresidueIndex p) := hmono h
      have h₂ : 2 < Nat.nth Nat.Prime (leastNonresidueIndex p) := by
        rw [← Nat.nth_prime_zero_eq_two]; exact hmono (by omega)
      simp only [h₁, h₂, h2, true_and]
  have h := hden'.tendsto_div hasPrimeDensity_eligible (by norm_num)
  convert h using 2
  have hd := half_lt_binaryTail_iff N
  rw [optimalError, pow_succ]
  split_ifs with h3
  · rw [min_eq_right (by linarith [hd.mpr h3])]; field_simp
  · rw [min_eq_left (by linarith [not_lt.mp (mt hd.mp h3)])]; field_simp

end Optimal

end RokickiConstant.PNT
