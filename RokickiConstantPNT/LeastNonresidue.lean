/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstantPNT.DigitDensity
import RokickiConstant.General.BitCoordinates
import RokickiConstant.General.DiscreteLawTransfer
import RokickiConstant.General.LeastNonresidue

/-!
# The distribution of the least quadratic nonresidue

For a fixed modulus `m` divisible by `4`, a fixed reduced class `c` modulo `m`, and a fixed finite
set `S` of odd primes not dividing `m`, the quadratic characters of the primes in `S` are
independent and equally likely on the primes `p ≡ c (mod m)`: each prescription of signs has
density `2⁻ᶜᵃʳᵈ ˢ` within the class (`hasPrimeDensity_signs`). The proof splits off one new prime
modulus at a time. By quadratic reciprocity the sign of a new prime `s` modulo `p` depends only on
`p` modulo `4` (fixed by the class) and `p` modulo `s`, and by the Chinese remainder theorem
exactly half of the reduced lifts of `c` modulo `m * s` carry each sign. The only prime of the
class that is not in a reduced lift is `s` itself, which has density zero. The prime number
theorem in arithmetic progressions gives each reduced lift the same weight.

Taking `m = 8` and the supplementary law at `2`, the least nonresidue of an odd prime is the
`t`-th prime (counting from `2` as the `0`-th) with relative frequency `2⁻⁽ᵗ⁺¹⁾`
(`tendsto_leastNonresidueIndex`), which is Erdős's fixed-rank law. Since these weights sum to
`1`, the transfer of discrete laws `tendsto_card_filter_div_card_of_atoms` gives the limiting
proportion of the odd primes whose least nonresidue lies in an arbitrary set of primes
(`tendsto_leastNonresidue`). Conditioning on the least nonresidue exceeding the `N`-th prime
(`tendsto_leastNonresidue_threshold`) gives Rokicki's constant `ρ` and each binary tail `{2ᴺρ}` as
the limiting proportion of least nonresidues congruent to `3` modulo `4`.

## Main definitions

* `RokickiConstant.PNT.primeCount P X`: the number of primes below `X` satisfying `P`.
* `RokickiConstant.PNT.HasPrimeDensity P c`: the count of primes satisfying `P`, normalized by
  `X / log X`, tends to `c`.

## Main statements

* `RokickiConstant.PNT.hasPrimeDensity_signs`: independent equally likely quadratic characters
  of finitely many new odd primes in a fixed reduced class modulo a multiple of `4`.
* `RokickiConstant.PNT.tendsto_leastNonresidueIndex`: the fixed-rank law `2⁻⁽ᵗ⁺¹⁾`.
* `RokickiConstant.PNT.tendsto_leastNonresidue`: the law for an arbitrary set of values.
* `RokickiConstant.PNT.tendsto_leastNonresidue_threshold`: the law conditional on the least
  nonresidue exceeding the `N`-th prime.
* `RokickiConstant.PNT.tendsto_leastNonresidue_mod_four`: the proportion of least nonresidues
  congruent to `3` modulo `4`, among the odd primes having `2` as a square, tends to `ρ`.
* `RokickiConstant.PNT.tendsto_leastNonresidue_binaryTail`: among the odd primes whose least
  nonresidue exceeds the `N`-th prime, that proportion tends to the binary tail `{2ᴺρ}`.

## References

* P. Erdős, *Remarks on number theory. I*, Mat. Lapok 12 (1961), 10–17, equation (7).

## Tags

least quadratic nonresidue, quadratic reciprocity, prime number theorem, natural density
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology Finset Real

namespace RokickiConstant.PNT

section Density

/-- The number of primes below the strict cutoff `X` satisfying `P`. -/
noncomputable def primeCount (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact #{p ∈ range X | p.Prime ∧ P p}

/-- The primes satisfying `P` have relative density `c` with respect to all primes: their count
below `X`, divided by `X / log X`, tends to `c`. -/
def HasPrimeDensity (P : ℕ → Prop) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ ↦ (primeCount P X : ℝ) * log X / X) atTop (𝓝 c)

private theorem tendsto_log_div_self :
    Tendsto (fun X : ℕ ↦ log X / X) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem primeCount_le_add {P Q : ℕ → Prop} (E : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ E → P p → Q p) (X : ℕ) :
    primeCount P X ≤ primeCount Q X + #E := by
  classical
  unfold primeCount
  refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at hp ⊢
  by_cases hpE : p ∈ E
  · exact Or.inr hpE
  · exact Or.inl ⟨hp.1, hp.2.1, h p hp.2.1 hpE hp.2.2⟩

theorem primeCount_congr {P Q : ℕ → Prop} (h : ∀ p, p.Prime → (P p ↔ Q p)) (X : ℕ) :
    primeCount P X = primeCount Q X := by
  simpa using le_antisymm (primeCount_le_add ∅ (fun p hp _ ↦ (h p hp).mp) X)
    (primeCount_le_add ∅ (fun p hp _ ↦ (h p hp).mpr) X)

/-- A density is unchanged by altering the predicate at finitely many primes. -/
theorem HasPrimeDensity.congr_finite {P Q : ℕ → Prop} {c : ℝ} (hP : HasPrimeDensity P c)
    (E : Finset ℕ) (h : ∀ p, p.Prime → p ∉ E → (P p ↔ Q p)) : HasPrimeDensity Q c := by
  have hdiff : Tendsto (fun X : ℕ ↦ ((primeCount Q X : ℝ) - primeCount P X) * log X / X) atTop
      (𝓝 0) := by
    have hb : Tendsto (fun X : ℕ ↦ (#E : ℝ) * (log X / X)) atTop (𝓝 0) := by
      simpa using tendsto_log_div_self.const_mul (#E : ℝ)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hl : 0 ≤ log X / X := div_nonneg (log_nonneg (by exact_mod_cast hX)) X.cast_nonneg
    have h₁ : (primeCount Q X : ℝ) ≤ primeCount P X + #E := by
      exact_mod_cast primeCount_le_add E (fun p hp hpE ↦ (h p hp hpE).mpr) X
    have h₂ : (primeCount P X : ℝ) ≤ primeCount Q X + #E := by
      exact_mod_cast primeCount_le_add E (fun p hp hpE ↦ (h p hp hpE).mp) X
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hl
  have hsum := hP.add hdiff
  rw [add_zero] at hsum
  exact hsum.congr fun X ↦ by ring

/-- Densities add over a finite family of predicates that are disjoint on the primes. -/
theorem HasPrimeDensity.sum {ι : Type*} {P : ℕ → Prop} (J : Finset ι) {Q : ι → ℕ → Prop}
    {c : ι → ℝ} (hQ : ∀ j ∈ J, HasPrimeDensity (Q j) (c j))
    (hdisj : ∀ p, p.Prime → ∀ j ∈ J, ∀ k ∈ J, Q j p → Q k p → j = k)
    (hP : ∀ p, p.Prime → (P p ↔ ∃ j ∈ J, Q j p)) : HasPrimeDensity P (∑ j ∈ J, c j) := by
  classical
  have hcount (X : ℕ) : (primeCount P X : ℝ) = ∑ j ∈ J, (primeCount (Q j) X : ℝ) := by
    have hbi : ({p ∈ range X | p.Prime ∧ P p} : Finset ℕ) =
        J.biUnion fun j ↦ {p ∈ range X | p.Prime ∧ Q j p} := by
      ext p
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨hX, hp, hPp⟩
        obtain ⟨j, hj, hQ⟩ := (hP p hp).mp hPp
        exact ⟨j, hj, hX, hp, hQ⟩
      · rintro ⟨j, hj, hX, hp, hQ⟩
        exact ⟨hX, hp, (hP p hp).mpr ⟨j, hj, hQ⟩⟩
    have hd : (J : Set ι).PairwiseDisjoint fun j ↦ ({p ∈ range X | p.Prime ∧ Q j p} : Finset ℕ) :=
      fun j hj k hk hjk ↦ disjoint_left.mpr fun p hpj hpk ↦ by
        simp only [mem_filter] at hpj hpk
        exact hjk (hdisj p hpj.2.1 j hj k hk hpj.2.2 hpk.2.2)
    unfold primeCount
    rw [← Nat.cast_sum]
    congr 1
    convert congrArg card hbi using 1
    · exact (card_biUnion hd).symm
  have h := tendsto_finsetSum J hQ
  refine h.congr fun X ↦ ?_
  simp only [hcount, sum_mul, sum_div]

/-- The prime number theorem in a reduced residue class, as a relative density. -/
theorem hasPrimeDensity_mod {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hlt : a < q) :
    HasPrimeDensity (· % q = a) (1 / q.totient) := by
  refine (tendsto_classCount_mul_log_div hq ha hlt).congr fun X ↦ ?_
  unfold classCount primeCount
  congr

/-- The odd primes have relative density `1`. -/
theorem hasPrimeDensity_two_lt : HasPrimeDensity (2 < ·) 1 := by
  have h := hasPrimeDensity_mod (q := 1) (a := 0) one_pos (Nat.coprime_zero_left 1 |>.mpr rfl)
    one_pos
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  refine h.congr_finite {2} fun p hp hp2 ↦ ?_
  have := hp.two_le
  simp only [mem_singleton] at hp2
  simp only [Nat.mod_one, true_iff]
  omega

/-- The ratio of two counts of primes tends to the ratio of their densities. -/
theorem HasPrimeDensity.tendsto_div {P Q : ℕ → Prop} {a b : ℝ} (hP : HasPrimeDensity P a)
    (hQ : HasPrimeDensity Q b) (hb : b ≠ 0) :
    Tendsto (fun X ↦ (primeCount P X : ℝ) / primeCount Q X) atTop (𝓝 (a / b)) := by
  refine (hP.div hQ hb).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hl : log X / X ≠ 0 := div_ne_zero (log_pos hX').ne' (by positivity)
  simp only [mul_div_assoc]
  exact mul_div_mul_right _ _ hl

end Density

section Signs

/-- **Independent equally likely signs.** Let `4 ∣ m` and let `c` be a reduced class modulo `m`.
For a finite set `S` of odd primes not dividing `m` and any prescription `ε` of which of them are
squares, the primes `p ≡ c (mod m)` with `s` a square modulo `p` exactly when `ε s`, for every
`s ∈ S`, have density `1 / (φ(m) 2^#S)`, a proportion `2^-#S` of the class. -/
theorem hasPrimeDensity_signs (S : Finset ℕ) (ε : ℕ → Prop) :
    ∀ m c : ℕ, 4 ∣ m → c < m → c.Coprime m → (∀ s ∈ S, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ m) →
      HasPrimeDensity (fun p ↦ p % m = c ∧ ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ ε s))
        (1 / (m.totient * 2 ^ #S)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m c _ hc hcop _
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, card_empty, pow_zero,
      mul_one]
    exact hasPrimeDensity_mod (by omega) hcop hc
  | insert s S hsS ih =>
    intro m c hm4 hc hcop hS
    obtain ⟨hs, hs2, hsm⟩ := hS s (mem_insert_self s S)
    have : Fact s.Prime := ⟨hs⟩
    have hm0 : 0 < m := by omega
    have hms0 : ((m : ℕ) : ZMod s) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    -- Lifts of `c` to the modulus `m * s`, indexed by the residues modulo `s`.
    set lift : ZMod s → ℕ := fun j ↦ c + m * j.val with hlift
    have hlift_lt (j : ZMod s) : lift j < m * s := by
      have := ZMod.val_lt j
      have : m * (j.val + 1) ≤ m * s := Nat.mul_le_mul_left m this
      simp only [hlift]; nlinarith
    have hlift_mod (j : ZMod s) : lift j % m = c := by
      simp only [hlift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hlift_cast (j : ZMod s) : ((lift j : ℕ) : ZMod s) = c + m * j := by
      simp [hlift]
    set η : Prop := ε s ↔ ¬(c % 4 = 3 ∧ s % 4 = 3)
    set J : Finset (ZMod s) :=
      univ.filter fun j ↦ ((lift j : ℕ) : ZMod s) ≠ 0 ∧ (IsSquare ((lift j : ℕ) : ZMod s) ↔ η)
    -- Half of the residues modulo `s` give reduced lifts with the prescribed sign.
    have hJ : 2 * #J = s - 1 := by
      let e : ZMod s ≃ ZMod s :=
        (Equiv.mulLeft₀ (m : ZMod s) hms0).trans (Equiv.addLeft (c : ZMod s))
      have he (j : ZMod s) : e j = c + m * j := rfl
      have : J = (univ.filter fun x : ZMod s ↦ x ≠ 0 ∧ (IsSquare x ↔ η)).map
          e.symm.toEmbedding := by
        ext j
        rw [mem_map_equiv, Equiv.symm_symm]
        simp only [J, mem_filter, mem_univ, true_and, he, hlift_cast]
      rw [this, card_map]
      exact card_filter_isSquare_iff hs2 η
    -- Facts about the primes of the class `c`, other than `s`.
    have hcodd : c % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
      have h3 : 2 ∣ Nat.gcd c m := Nat.dvd_gcd h2 (dvd_trans (by norm_num) hm4)
      rw [hcop.gcd_eq_one] at h3
      omega
    have hclass {p : ℕ} (hpc : p % m = c) : p % 4 = c % 4 ∧ p ≠ 2 := by
      have h4 : p % 4 = c % 4 := by rw [← hpc, Nat.mod_mod_of_dvd p hm4]
      refine ⟨h4, fun hp2 ↦ ?_⟩
      have : p % 2 = c % 2 := by rw [← hpc, Nat.mod_mod_of_dvd p (dvd_trans (by norm_num) hm4)]
      omega
    have hsign {p : ℕ} (hp : p.Prime) (hps : p ≠ s) (hpc : p % m = c) :
        (IsSquare (s : ZMod p) ↔ ε s) ↔ (IsSquare (p : ZMod s) ↔ η) := by
      obtain ⟨h4, hp2⟩ := hclass hpc
      rw [isSquare_prime_iff hp hs hp2 hs2 hps, h4]
      tauto
    have hS' : ∀ t ∈ S, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ m * s := by
      intro t ht
      obtain ⟨htp, ht2, htm⟩ := hS t (mem_insert_of_mem ht)
      refine ⟨htp, ht2, fun hdvd ↦ ?_⟩
      rcases (Nat.Prime.dvd_mul htp).mp hdvd with h | h
      · exact htm h
      · exact hsS (((Nat.prime_dvd_prime_iff_eq htp hs).mp h) ▸ ht)
    have hdens : ∀ j ∈ J, HasPrimeDensity
        (fun p ↦ p % (m * s) = lift j ∧ ∀ t ∈ S, (IsSquare (t : ZMod p) ↔ ε t))
        (1 / ((m * s).totient * 2 ^ #S)) := by
      intro j hj
      have hj0 : ((lift j : ℕ) : ZMod s) ≠ 0 := (mem_filter.mp hj).2.1
      refine ih (m * s) (lift j) (dvd_mul_of_dvd_left hm4 s) (hlift_lt j) ?_ hS'
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [hlift, Nat.coprime_add_mul_left_left]; exact hcop
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hs, ← ZMod.natCast_eq_zero_iff]
        exact hj0
    -- The residue of a prime of the class modulo `m * s`, and its image modulo `s`.
    have hmodms {p : ℕ} (hpc : p % m = c) : p % (m * s) = lift ((p / m : ℕ) : ZMod s) := by
      simp only [hlift, ZMod.val_natCast, Nat.mod_mul, hpc]
    have hcastp (p : ℕ) : (p : ZMod s) = ((p % (m * s) : ℕ) : ZMod s) :=
      (ZMod.natCast_eq_natCast_iff' p _ s).mpr (Nat.mod_mod_of_dvd p (dvd_mul_left s m)).symm
    have hsum := HasPrimeDensity.sum (P := fun p ↦ p ≠ s ∧ p % m = c ∧
        ∀ t ∈ insert s S, (IsSquare (t : ZMod p) ↔ ε t)) J hdens ?_ ?_
    · rw [sum_const, nsmul_eq_mul] at hsum
      have hval : (#J : ℝ) * (1 / ((m * s).totient * 2 ^ #S)) =
          1 / (m.totient * 2 ^ #(insert s S)) := by
        have hcopms : m.Coprime s :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsm)
        rw [Nat.totient_mul hcopms, Nat.totient_prime hs, card_insert_of_notMem hsS, pow_succ]
        have hJ' : (#J : ℝ) * 2 = s - 1 := by
          have : ((2 * #J : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) := by rw [hJ]
          push_cast [Nat.cast_sub hs.one_le] at this; linarith
        have hJ0 : (#J : ℝ) ≠ 0 := by
          intro h0
          have := hs.two_le
          have : (2 : ℝ) ≤ s := by exact_mod_cast this
          rw [h0] at hJ'; linarith
        have hm' : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm0).ne'
        push_cast [Nat.cast_sub hs.one_le]
        rw [← hJ']
        field_simp
      rw [hval] at hsum
      refine hsum.congr_finite {s} fun p _ hps ↦ ?_
      simp only [mem_singleton] at hps
      simp only [hps, ne_eq, not_false_eq_true, true_and]
    · intro p _ j _ k _ hjp hkp
      have h := hjp.1.symm.trans hkp.1
      simp only [hlift, Nat.add_left_cancel_iff] at h
      exact ZMod.val_injective s (Nat.eq_of_mul_eq_mul_left hm0 h)
    · intro p hp
      constructor
      · rintro ⟨hps, hpc, hsq⟩
        have hp0 : (p : ZMod s) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun h ↦ hps ((Nat.prime_dvd_prime_iff_eq hs hp).mp h).symm
        have hpj : (p : ZMod s) = ((lift ((p / m : ℕ) : ZMod s) : ℕ) : ZMod s) := by
          rw [hcastp p, hmodms hpc]
        refine ⟨((p / m : ℕ) : ZMod s), ?_, hmodms hpc, fun t ht ↦ hsq t (mem_insert_of_mem ht)⟩
        simp only [J, mem_filter, mem_univ, true_and, ← hpj]
        exact ⟨hp0, (hsign hp hps hpc).mp (hsq s (mem_insert_self s S))⟩
      · rintro ⟨j, hj, hpj, hsq⟩
        have hjJ := (mem_filter.mp hj).2
        have hpc : p % m = c := by rw [← Nat.mod_mul_right_mod, hpj, hlift_mod]
        have hcast : (p : ZMod s) = ((lift j : ℕ) : ZMod s) := by rw [hcastp p, hpj]
        have hps : p ≠ s := by
          rintro rfl
          exact hjJ.1 (by rw [← hcast, ZMod.natCast_self])
        refine ⟨hps, hpc, ?_⟩
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact (hsign hp hps hpc).mpr (hcast ▸ hjJ.2)
        · exact hsq t ht

end Signs

section FixedRank

private theorem mod_eight_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

private theorem hasPrimeDensity_mod_eight {j : ℕ} (hj : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7) :
    HasPrimeDensity (· % 8 = j) (1 / 4) := by
  have h := hasPrimeDensity_mod (q := 8) (a := j) (by norm_num)
    (by rcases hj with rfl | rfl | rfl | rfl <;> decide) (by omega)
  rwa [show Nat.totient 8 = 4 by decide, Nat.cast_ofNat] at h

/-- The primes of index below `u + 1` are `2` and the first `u` odd primes. -/
private theorem forall_lt_succ_nth_prime {Q : ℕ → Prop} (u : ℕ) :
    (∀ i < u + 1, Q (Nat.nth Nat.Prime i)) ↔ Q 2 ∧ ∀ k < u, Q (oddPrime k) := by
  rw [Nat.forall_lt_succ_left, Nat.nth_prime_zero_eq_two]
  rfl

/-- **Erdős's fixed-rank law.** The odd primes whose least nonresidue is the `t`-th prime
(counting from `2` as the `0`-th) have relative density `2⁻⁽ᵗ⁺¹⁾`. -/
theorem hasPrimeDensity_leastNonresidueIndex (t : ℕ) :
    HasPrimeDensity (fun p ↦ 2 < p ∧ leastNonresidueIndex p = t) ((1 / 2) ^ (t + 1)) := by
  classical
  rcases t with _ | u
  · have h := HasPrimeDensity.sum (P := fun p ↦ p % 8 = 3 ∨ p % 8 = 5) {3, 5}
      (Q := fun j p ↦ p % 8 = j) (c := fun _ ↦ 1 / 4)
      (fun j hj ↦ hasPrimeDensity_mod_eight (by simp only [mem_insert, mem_singleton] at hj; omega))
      (fun p _ j _ k _ hj hk ↦ hj.symm.trans hk) (fun p _ ↦ by simp)
    rw [sum_const, card_pair (by norm_num), nsmul_eq_mul] at h
    norm_num at h
    norm_num
    refine h.congr_finite {2} fun p hp hp2 ↦ ?_
    simp only [mem_singleton] at hp2
    have : Fact p.Prime := ⟨hp⟩
    rw [leastNonresidueIndex_eq_iff hp2, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat,
      ZMod.exists_sq_eq_two_iff hp2]
    have := hp.two_le
    have := mod_eight_of_odd hp hp2
    simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
    omega
  · set S : Finset ℕ := (range (u + 1)).image oddPrime
    have hcard : #S = u + 1 := by
      rw [card_image_of_injective _ oddPrime_strictMono.injective, card_range]
    have hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ 8 := by
      intro s hs
      obtain ⟨k, -, rfl⟩ := mem_image.mp hs
      have h3 : 3 ≤ oddPrime k := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le k)
      refine ⟨prime_oddPrime k, by omega, fun hdvd ↦ ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq (prime_oddPrime k) Nat.prime_two).mp
        ((prime_oddPrime k).dvd_of_dvd_pow (n := 3) (by norm_num; exact hdvd))
      omega
    have hdens (j : ℕ) (hj : j = 1 ∨ j = 7) : HasPrimeDensity
        (fun p ↦ p % 8 = j ∧ ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ s ≠ oddPrime u))
        (1 / (4 * 2 ^ (u + 1))) := by
      have h := hasPrimeDensity_signs S (· ≠ oddPrime u) 8 j (by norm_num) (by omega)
        (by rcases hj with rfl | rfl <;> decide) hS
      rwa [show Nat.totient 8 = 4 by decide, hcard, Nat.cast_ofNat] at h
    have h := HasPrimeDensity.sum (P := fun p ↦ (p % 8 = 1 ∨ p % 8 = 7) ∧
        ∀ s ∈ S, (IsSquare (s : ZMod p) ↔ s ≠ oddPrime u)) {1, 7}
      (fun j hj ↦ hdens j (by simp only [mem_insert, mem_singleton] at hj; omega))
      (fun p _ j _ k _ hj hk ↦ hj.1.symm.trans hk.1)
      (fun p _ ↦ by simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto)
    rw [sum_const, card_pair (by norm_num), nsmul_eq_mul] at h
    convert h.congr_finite {2} ?_ using 1
    · rw [pow_succ, pow_succ, one_div_pow, Nat.cast_ofNat]
      field_simp
      ring
    intro p hp hp2
    simp only [mem_singleton] at hp2
    have : Fact p.Prime := ⟨hp⟩
    rw [leastNonresidueIndex_eq_iff hp2,
      forall_lt_succ_nth_prime (Q := fun q ↦ IsSquare (q : ZMod p)) u, Nat.cast_ofNat,
      ZMod.exists_sq_eq_two_iff hp2, ← oddPrime]
    have h2p : 2 < p := by have := hp.two_le; omega
    have hS' : (∀ s ∈ S, (IsSquare (s : ZMod p) ↔ s ≠ oddPrime u)) ↔
        (∀ k < u, IsSquare (oddPrime k : ZMod p)) ∧ ¬IsSquare (oddPrime u : ZMod p) := by
      simp only [S, mem_image, mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        oddPrime_strictMono.injective.ne_iff]
      constructor
      · intro h
        exact ⟨fun k hk ↦ (h k (by omega)).mpr (by omega), fun h' ↦ (h u (by omega)).mp h' rfl⟩
      · rintro ⟨h₁, h₂⟩ k hk
        rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hk | rfl
        · exact ⟨fun _ ↦ hk.ne, fun _ ↦ h₁ k hk⟩
        · exact ⟨fun h ↦ absurd h h₂, fun h ↦ absurd rfl h⟩
    rw [hS']
    tauto

/-- The odd primes below `X`, the population for the limiting proportions. -/
private noncomputable def oddPrimes (X : ℕ) : Finset ℕ := by
  classical
  exact {p ∈ range X | p.Prime ∧ 2 < p}

private theorem primeCount_eq_card_filter (B : ℕ → Prop) [DecidablePred B] (X : ℕ) :
    primeCount (fun p ↦ 2 < p ∧ B p) X = #((oddPrimes X).filter B) := by
  classical
  unfold primeCount oddPrimes
  congr 1
  ext p
  simp [and_assoc]

private theorem eventually_primeCount_two_lt_ne_zero :
    ∀ᶠ X in atTop, (primeCount (2 < ·) X : ℝ) ≠ 0 := by
  filter_upwards [eventually_ge_atTop 4] with X hX
  have h := primeCount_le_add (P := fun p ↦ p = 3) (Q := (2 < ·)) ∅ (fun p _ _ h ↦ by omega) X
  have h3 : primeCount (fun p ↦ p = 3) X = 1 := by
    classical
    unfold primeCount
    rw [card_eq_one]
    exact ⟨3, by ext p; simp only [mem_filter, mem_range, mem_singleton]; constructor <;>
      [exact fun h ↦ h.2.2; exact fun h ↦ by subst h; exact ⟨by omega, Nat.prime_three, rfl⟩]⟩
  rw [h3] at h
  simp only [card_empty, add_zero] at h
  exact_mod_cast (by omega : primeCount (2 < ·) X ≠ 0)

private theorem hasSum_half_pow_succ : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
  convert hasSum_geometric_two' 1 using 1
  ext n
  rw [pow_succ, one_div_pow]
  ring

/-- The fixed-rank law as a limiting proportion among the odd primes. -/
theorem tendsto_leastNonresidueIndex (t : ℕ) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ leastNonresidueIndex p = t) X : ℝ) /
      primeCount (2 < ·) X) atTop (𝓝 ((1 / 2) ^ (t + 1))) := by
  simpa using (hasPrimeDensity_leastNonresidueIndex t).tendsto_div hasPrimeDensity_two_lt
    one_ne_zero

/-- **The law of the least nonresidue for an arbitrary set of indices.** The proportion of the
odd primes whose least nonresidue has index in `A` tends to `∑ t ∈ A, 2⁻⁽ᵗ⁺¹⁾`. -/
theorem tendsto_leastNonresidueIndex_mem (A : ℕ → Prop) [DecidablePred A] :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ A (leastNonresidueIndex p)) X : ℝ) /
      primeCount (2 < ·) X) atTop (𝓝 (∑' t, if A t then ((1 : ℝ) / 2) ^ (t + 1) else 0)) := by
  classical
  have hpop (X : ℕ) : primeCount (2 < ·) X = #(oddPrimes X) := by
    simpa using primeCount_eq_card_filter (fun _ ↦ True) X
  have h := tendsto_card_filter_div_card_of_atoms oddPrimes leastNonresidueIndex
    hasSum_half_pow_succ (fun n ↦ by positivity)
    (eventually_primeCount_two_lt_ne_zero.mono fun X hX ↦ by
      rw [hpop] at hX; exact card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hX)))
    (fun t ↦ by
      simpa only [primeCount_eq_card_filter, hpop] using tendsto_leastNonresidueIndex t) A
  simpa only [primeCount_eq_card_filter, hpop] using h

/-- **The law of the least nonresidue for an arbitrary set of values.** The proportion of the odd
primes whose least nonresidue satisfies `B` tends to the sum of `2⁻⁽ᵗ⁺¹⁾` over the indices `t`
of the primes satisfying `B`. -/
theorem tendsto_leastNonresidue (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ B (leastNonresidue p)) X : ℝ) /
      primeCount (2 < ·) X) atTop
      (𝓝 (∑' t, if B (Nat.nth Nat.Prime t) then ((1 : ℝ) / 2) ^ (t + 1) else 0)) := by
  refine (tendsto_leastNonresidueIndex_mem fun t ↦ B (Nat.nth Nat.Prime t)).congr fun X ↦ ?_
  congr 2
  refine primeCount_congr (fun p hp ↦ and_congr_right fun h2p ↦ ?_) X
  have : Fact p.Prime := ⟨hp⟩
  rw [nth_leastNonresidueIndex (by omega)]

/-- Shifting past the first `N + 1` indices in the weighted sum restricted to indices beyond `N`.
-/
private theorem tsum_nth_lt (N : ℕ) (C : ℕ → Prop) [DecidablePred C] :
    (∑' t, if Nat.nth Nat.Prime N < Nat.nth Nat.Prime t ∧ C t then ((1 : ℝ) / 2) ^ (t + 1)
      else 0) = (1 / 2) ^ (N + 1) * ∑' k, if C (k + N + 1) then ((1 : ℝ) / 2) ^ (k + 1) else 0 := by
  classical
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set f : ℕ → ℝ := fun t ↦
    if Nat.nth Nat.Prime N < Nat.nth Nat.Prime t ∧ C t then (1 / 2) ^ (t + 1) else 0
  have hf : Summable f := Summable.of_nonneg_of_le (fun t ↦ by simp only [f]; split_ifs <;>
    positivity) (fun t ↦ by simp only [f]; split_ifs <;> simp) hasSum_half_pow_succ.summable
  rw [← hf.sum_add_tsum_nat_add (N + 1), sum_eq_zero, zero_add, ← tsum_mul_left]
  · refine tsum_congr fun k ↦ ?_
    have hlt : Nat.nth Nat.Prime N < Nat.nth Nat.Prime (k + N + 1) := hmono (by omega)
    simp only [f, ← add_assoc, hlt, true_and]
    split_ifs
    · rw [← pow_add]; ring_nf
    · simp
  · intro t ht
    have : ¬Nat.nth Nat.Prime N < Nat.nth Nat.Prime t :=
      not_lt.mpr (hmono.monotone (by simp only [mem_range] at ht; omega))
    simp [f, this]

/-- **The law conditional on a threshold.** Among the odd primes whose least nonresidue exceeds
the `N`-th prime, the proportion whose least nonresidue satisfies `B` tends to the sum of
`2⁻⁽ᵏ⁺¹⁾` over those `k` for which the prime of index `N + 1 + k` satisfies `B`. -/
theorem tendsto_leastNonresidue_threshold (N : ℕ) (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ Nat.nth Nat.Prime N < leastNonresidue p ∧
      B (leastNonresidue p)) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ Nat.nth Nat.Prime N < leastNonresidue p) X) atTop
      (𝓝 (∑' k, if B (Nat.nth Nat.Prime (k + N + 1)) then ((1 : ℝ) / 2) ^ (k + 1) else 0)) := by
  classical
  have h₁ := tendsto_leastNonresidue fun r ↦ Nat.nth Nat.Prime N < r ∧ B r
  have h₂ := tendsto_leastNonresidue fun r ↦ Nat.nth Nat.Prime N < r
  rw [tsum_nth_lt N fun t ↦ B (Nat.nth Nat.Prime t)] at h₁
  have h₂' := tsum_nth_lt N fun _ ↦ True
  simp only [and_true, ite_true, hasSum_half_pow_succ.tsum_eq, mul_one] at h₂'
  rw [h₂'] at h₂
  have h := h₁.div h₂ (by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_primeCount_two_lt_ne_zero] with X hX
  exact div_div_div_cancel_right₀ hX _ _

end FixedRank

section Rokicki

/-- **The least nonresidue and the binary tails of `ρ`.** Among the odd primes whose least
nonresidue exceeds the `N`-th prime, the proportion of least nonresidues congruent to `3` modulo
`4` tends to the binary tail `{2ᴺρ}`. The case `N = 0` conditions on `2` being a square. -/
theorem tendsto_leastNonresidue_binaryTail (N : ℕ) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ Nat.nth Nat.Prime N < leastNonresidue p ∧
      leastNonresidue p % 4 = 3) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ Nat.nth Nat.Prime N < leastNonresidue p) X) atTop
      (𝓝 (binaryTail rokickiDigit N)) := by
  convert tendsto_leastNonresidue_threshold N (· % 4 = 3) using 2
  refine tsum_congr fun k ↦ ?_
  rw [rokickiDigit, show N + k + 1 = k + N + 1 by ring]
  split_ifs <;> simp

/-- **Rokicki's constant as a density.** Among the odd primes for which `2` is a square, the
proportion whose least nonresidue is congruent to `3` modulo `4` tends to `ρ`. -/
theorem tendsto_leastNonresidue_mod_four :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      leastNonresidue p % 4 = 3) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop
      (𝓝 rokickiConstant) := by
  have h := tendsto_leastNonresidue_binaryTail 0
  rwa [Nat.nth_prime_zero_eq_two, binaryTail_zero] at h

/-- **The prime-bit coordinates as densities.** Among the odd primes for which `2` is a square,
the proportion whose least nonresidue has bit `j` equal to `1` tends to `ρⱼ`. -/
theorem tendsto_leastNonresidue_testBit (j : ℕ) :
    Tendsto (fun X ↦ (primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
      (leastNonresidue p).testBit j) X : ℝ) /
        primeCount (fun p ↦ 2 < p ∧ 2 < leastNonresidue p) X) atTop
      (𝓝 (primeBitCoordinate j)) := by
  have h := tendsto_leastNonresidue_threshold 0 fun r ↦ r.testBit j
  rw [Nat.nth_prime_zero_eq_two] at h
  convert h using 2
  refine tsum_congr fun k ↦ ?_
  rw [primeBit, Nat.testBit_eq_decide_div_mod_eq, add_zero, ← oddPrime]
  rcases Nat.mod_two_eq_zero_or_one (oddPrime k / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp [h1]

end Rokicki

end RokickiConstant.PNT
