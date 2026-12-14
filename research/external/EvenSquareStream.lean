/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareProduct

/-! # The digit sequence produced by a residue stream -/

open Filter Finset Topology MeasureTheory
namespace RokickiConstant.EvenSquares

/-- Nonzero residues always survive. In odd parity we also retain the first
zero residue at an odd prime in class three. -/
def keep (ω : Stream) (i : ℕ) : Prop :=
  ω (i + 1) ≠ 0 ∨ (ω 0 ≠ 0 ∧ oddPrime i % 4 = 3 ∧
    ∀ r < i, ω (r + 1) = 0 → oddPrime r % 4 ≠ 3)

theorem keep_congr {n : ℕ} {ω τ : Stream} (h : initial n ω = initial n τ) {i : ℕ} (hi : i < n) :
    keep ω i ↔ keep τ i := by
  have he (j : ℕ) (hj : j ≤ n) : ω j = τ j :=
    congrFun h ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  unfold keep
  rw [he (i + 1) hi, he 0 (Nat.zero_le n)]
  exact or_congr_right <| and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun r ↦ imp_congr_right fun hr ↦ by rw [he (r + 1) (by omega)]

private theorem odd_dvd_double (i m : ℕ) : oddPrime i ∣ 2 * m ↔ oddPrime i ∣ m := by
  have h3 := oddPrime_strictMono.monotone (Nat.zero_le i)
  rw [oddPrime_zero] at h3
  rw [(prime_oddPrime i).dvd_mul]
  simp [Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h3]

theorem keep_residues (m i : ℕ) :
    keep (residues m) i ↔ fresh (2 * m) (oddPrime i) := by
  have h3 := oddPrime_strictMono.monotone (Nat.zero_le i)
  rw [oddPrime_zero] at h3
  have hz (j : ℕ) : residues m (j + 1) = 0 ↔ oddPrime j ∣ m :=
    ZMod.natCast_eq_zero_iff m (base (j + 1))
  have he : residues m 0 = 0 ↔ 4 ∣ 2 * m := by
    change (m : ZMod (base 0)) = 0 ↔ _
    rw [ZMod.natCast_eq_zero_iff, base, Nat.nth_prime_zero_eq_two]
    omega
  simp only [keep, fresh, prime_oddPrime, ne_eq, hz, he, odd_dvd_double,
    show oddPrime i ≠ 2 by omega, not_false_eq_true, true_and]
  refine or_congr_right <| and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h q hq hp hd
    by_cases h2 : q = 2
    · omega
    obtain ⟨r, rfl⟩ := oddPrime_index hp (by have := hp.two_le; omega)
    exact h r (oddPrime_strictMono.lt_iff_lt.mp hq) ((odd_dvd_double r m).mp hd)
  · intro h r hr hd
    exact h _ (oddPrime_strictMono hr) (prime_oddPrime r) (dvd_mul_of_dvd_right hd 2)

/-- Read the retained prime digits. On streams with finitely many retained digits,
the totalized enumeration supplies arbitrary remaining digits. -/
noncomputable def readStream (ω : Stream) : ℝ :=
  binaryTail (Real.rokickiDigit ∘ Nat.nth (keep ω)) 0

theorem readStream_mem (ω : Stream) : readStream ω ∈ Set.Icc (0 : ℝ) 1 :=
  binaryTail_mem_Icc (fun _ ↦ Real.rokickiDigit_le_one _) 0

theorem readStream_residues {m : ℕ} (hm : 0 < m) :
    readStream (residues m) = classMass (2 * m) := by
  have he : keep (residues m) = fun i ↦ fresh (2 * m) (oddPrime i) :=
    funext fun i ↦ propext (keep_residues m i)
  rw [readStream, he, classMass_eq]
  congr 2
  funext i
  have h := Nat.nth_comp_of_strictMono (p := fresh (2 * m)) (n := i) oddPrime_strictMono
    (fun p hp ↦ oddPrime_index hp.1 (by have := hp.1.two_le; have := hp.2.1; omega))
    (fun h ↦ (fresh_infinite (by omega : 2 ≤ 2 * m) h).elim)
  unfold bit
  rw [← h]
  rfl

end RokickiConstant.EvenSquares
