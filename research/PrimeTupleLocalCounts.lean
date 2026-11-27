/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTupleSelberg
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Local multiplicities of a tuple sieve -/

namespace RokickiConstant.PrimeTupleSelberg
open Finset

/-- Evaluate the product of affine translates in a commutative ring. -/
def tupleValue {R : Type*} [CommRing R] (T : Finset ℕ) (x : R) : R :=
  ∏ a ∈ T, (x + a)

/-- Roots of the whole product modulo d, including simultaneous roots in
different CRT components coming from different translates. -/
abbrev Root (T : Finset ℕ) (d : ℕ) := {x : ZMod d // tupleValue T x = 0}

/-- Exact coprime factorization, including primes dividing offset differences. -/
def rootEquiv (T : Finset ℕ) {m n : ℕ} (h : m.Coprime n) :
    Root T (m * n) ≃ Root T m × Root T n :=
  ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv (p := fun x ↦ tupleValue T x = 0)
    (q := fun x ↦ tupleValue T x.1 = 0 ∧ tupleValue T x.2 = 0) (by
      intro x
      rw [← (ZMod.chineseRemainder h).map_eq_zero_iff]
      simp [tupleValue, Prod.ext_iff, Prod.fst_prod, Prod.snd_prod])).trans (Equiv.subtypeProdEquivProd
        (p := fun x : ZMod m ↦ tupleValue T x = 0) (q := fun x : ZMod n ↦ tupleValue T x = 0))

/-- Number of starts in a half-open interval for which the modulus divides
the product of all translates. -/
def localCount (T : Finset ℕ) (d X : ℕ) : ℕ :=
  ((range X).filter fun n ↦ d ∣ shiftProduct T n).card

/-- The remainder from incomplete periods is at most one per local root. -/
def intervalErrorBound : Prop := ∀ (T : Finset ℕ) {d : ℕ}, 0 < d → ∀ X : ℕ,
    |(localCount T d X : ℝ) - X / d * localCount T d d| ≤ localCount T d d

private theorem value_natCast (T : Finset ℕ) (n d : ℕ) :
    tupleValue T (n : ZMod d) = (shiftProduct T n : ℕ) := by
  simp [tupleValue, shiftProduct]

/-- The complete period count equals the number of roots in the residue ring. -/
theorem localCount_eq_card_root (T : Finset ℕ) (d : ℕ) [NeZero d] :
    localCount T d d = Fintype.card (Root T d) := by
  classical
  unfold localCount
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun n ↦ ⟨(n.val : ZMod d), ?_⟩, fun x ↦ ⟨x.val.val, ?_⟩, ?_, ?_⟩
  · rw [value_natCast, ZMod.natCast_eq_zero_iff]
    exact (mem_filter.mp n.property).2
  · refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, ← value_natCast, ZMod.natCast_zmod_val]
    exact x.property
  · intro n
    exact Subtype.ext ((ZMod.val_natCast ..).trans
      (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp n.property).1)))
  · intro x
    exact Subtype.ext (ZMod.natCast_zmod_val _)

/-- Exact CRT multiplicity of the complete local counts. -/
theorem localCount_mul (T : Finset ℕ) {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    localCount T (m * n) (m * n) = localCount T m m * localCount T n n := by
  simp only [localCount_eq_card_root]
  rw [Fintype.card_congr (rootEquiv T h), Fintype.card_prod]

/-- At every prime the root count is the number of distinct offset residues.
Collisions are retained at primes dividing a difference. -/
theorem localCount_prime (T : Finset ℕ) (p : ℕ) [Fact p.Prime] :
    localCount T p p = (T.image fun a : ℕ ↦ -(a : ZMod p)).card := by
  classical
  rw [localCount_eq_card_root]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  symm
  simp only [mem_image, tupleValue, Finset.prod_eq_zero_iff]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ by
    rw [eq_comm, ← eq_neg_iff_add_eq_zero]

/-- Beyond every offset, the exact local dimension is the number of shifts. -/
theorem localCount_prime_of_lt (T : Finset ℕ) {p : ℕ} [Fact p.Prime]
    (hp : ∀ a ∈ T, a < p) : localCount T p p = T.card := by
  rw [localCount_prime]
  apply card_image_of_injOn
  intro a ha b hb h
  have hn : (a : ZMod p) = (b : ZMod p) := neg_inj.mp h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hp a ha), Nat.mod_eq_of_lt (hp b hb)] using
    congrArg ZMod.val hn

/-- A missed prime tuple must start at or below the largest sieving prime.
No admissibility or squarefreeness assumption is needed for this comparison. -/
theorem prime_tuple_count_le (T : Finset ℕ) {P z : ℕ}
    (hz : ∀ q : ℕ, q.Prime → q ∣ P → q ≤ z) (X : ℕ) :
    ((range X).filter fun n ↦ ∀ a ∈ T, (n + a).Prime).card ≤ z + 1 +
      ((range X).filter fun n ↦ P.Coprime (shiftProduct T n)).card := by
  classical
  calc
    _ ≤ ((range (z + 1)) ∪ ((range X).filter fun n ↦ P.Coprime (shiftProduct T n))).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnX, ht⟩ := mem_filter.mp hn
      by_cases h : n ≤ z
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · apply mem_union_right
        refine mem_filter.mpr ⟨hnX, Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_⟩
        have hprime := ht a ha
        apply Nat.Coprime.symm
        apply hprime.coprime_iff_not_dvd.mpr
        intro hd
        have := hz _ hprime hd
        omega
    _ ≤ _ := by
      simpa using card_union_le (range (z + 1))
        ((range X).filter fun n ↦ P.Coprime (shiftProduct T n))

private theorem shift_dvd_iff (T : Finset ℕ) (d b n : ℕ) :
    d ∣ shiftProduct T (d * b + n) ↔ d ∣ shiftProduct T n := by
  simp [← ZMod.natCast_eq_zero_iff, shiftProduct]

private theorem localCount_split (T : Finset ℕ) (d b r : ℕ) :
    localCount T d (d * b + r) = localCount T d (d * b) + localCount T d r := by
  classical
  have H (X : ℕ) : localCount T d X = ∑ n ∈ range X,
      (if d ∣ shiftProduct T n then 1 else 0) := by simp [localCount]
  simp only [H]
  rw [Finset.sum_range_add]
  simp [shift_dvd_iff]

private theorem localCount_blocks (T : Finset ℕ) (d b : ℕ) :
    localCount T d (d * b) = b * localCount T d d := by
  induction b with
  | zero => simp [localCount]
  | succ b ih => rw [Nat.mul_succ, localCount_split, ih, Nat.succ_mul]

theorem intervalErrorBound_proof : intervalErrorBound := by
  intro T d hd X
  let q := X / d
  let r := X % d
  have hX : X = d * q + r := (Nat.div_add_mod X d).symm
  have hr : r < d := Nat.mod_lt _ hd
  have hcount : localCount T d X = q * localCount T d d + localCount T d r := by
    conv_lhs => rw [hX, localCount_split, localCount_blocks]
  have hle : localCount T d r ≤ localCount T d d := by
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.range_mono hr.le)
  have hquot : (X : ℝ) / d = q + (r : ℝ) / d := by
    apply (div_eq_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)).2
    rw [add_mul, div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0), mul_comm]
    exact_mod_cast hX
  have hfrac : (r : ℝ) / d ≤ 1 := (div_le_one (by exact_mod_cast hd)).2 (by exact_mod_cast hr.le)
  rw [hcount, Nat.cast_add, Nat.cast_mul, hquot, add_mul]
  have hprod := mul_le_of_le_one_left (Nat.cast_nonneg (localCount T d d) :
    (0 : ℝ) ≤ localCount T d d) hfrac
  have hpos : 0 ≤ (r : ℝ) / d * localCount T d d := by positivity
  rw [abs_le]
  constructor <;> linarith [show (localCount T d r : ℝ) ≤ localCount T d d by exact_mod_cast hle,
    Nat.cast_nonneg (α := ℝ) (localCount T d r)]

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.localCount_mul
#print axioms RokickiConstant.PrimeTupleSelberg.localCount_prime
#print axioms RokickiConstant.PrimeTupleSelberg.localCount_prime_of_lt
#print axioms RokickiConstant.PrimeTupleSelberg.prime_tuple_count_le
#print axioms RokickiConstant.PrimeTupleSelberg.intervalErrorBound_proof
