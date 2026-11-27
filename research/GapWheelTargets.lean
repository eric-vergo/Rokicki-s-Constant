/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosTailOrbit

/-! # Targets for lower bounds on weighted prime gaps from coprime residue classes -/

open Filter Topology
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

/-- A weighted tail at most B forces all of the next k primes into an interval of length
at most 2^k B beginning at the starting prime. -/
def spanBound : Prop := ∀ n k : ℕ, ∀ B : ℝ, gapTail n ≤ B →
  (Nat.nth Nat.Prime (n + k) : ℝ) - Nat.nth Nat.Prime n ≤ 2 ^ k * B

/-- The successive positive integers coprime to `W` that lie strictly above `p`. -/
noncomputable def coprimeSuccessor (W p j : ℕ) : ℕ :=
  Nat.nth (fun x ↦ p < x ∧ x.Coprime W) j

/-- The discounted gaps obtained by visiting every coprime integer after the starting one. -/
noncomputable def wheelValue (W p : ℕ) : ℝ :=
  ∑' j : ℕ, ((coprimeSuccessor W p j -
    (if j = 0 then p else coprimeSuccessor W p (j - 1)) : ℕ) : ℝ) / 2 ^ (j + 1)

/-- The total weight of the coprime integers strictly between successive primes. -/
noncomputable def skippedWeight (W n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ioo (Nat.nth Nat.Prime n) (Nat.nth Nat.Prime (n + 1)) with x.Coprime W,
    wheelValue W x

/-- All primes from the starting index onward survive sieving by the prime factors of `W`. -/
def beyondFactors (W n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ W → q < Nat.nth Nat.Prime n

/-- The surplus over the coprime-integer lower bound is the discounted weight of skipped
coprime integers. The statement includes convergence of the surplus series. -/
def skippedCompositeIdentity : Prop :=
  ∀ W n : ℕ, 0 < W → beyondFactors W n →
    HasSum (fun j : ℕ ↦ skippedWeight W (n + j) / 2 ^ (j + 1))
      (gapTail n - wheelValue W (Nat.nth Nat.Prime n))

/-- Strictness follows from a later composite coprime to the modulus. -/
def strictLowerBound : Prop :=
  ∀ W n : ℕ, 0 < W → beyondFactors W n → wheelValue W (Nat.nth Nat.Prime n) < gapTail n

/-- For modulus six the lower bound depends on which of its two units starts the walk. -/
def modulusSix : Prop := ∀ n : ℕ, 3 < Nat.nth Nat.Prime n →
  (if Nat.nth Nat.Prime n % 6 = 1 then (10 : ℝ) / 3 else 8 / 3) < gapTail n

/-- Three unit classes modulo 210 cannot give a weighted gap within 3/8 above six. -/
def excludesThreeClasses : Prop := ∀ n : ℕ, 7 < Nat.nth Nat.Prime n →
  Nat.nth Nat.Prime n % 210 ∈ ({1, 113, 199} : Finset ℕ) → (51 : ℝ) / 8 < gapTail n


/-- The full residual gap tail can be retained in the span inequality. -/
theorem span_add_gapTail_le (n k : ℕ) :
    (Nat.nth Nat.Prime (n + k) : ℝ) - Nat.nth Nat.Prime n + gapTail (n + k) ≤
      2 ^ k * gapTail n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := gapTail_succ (n + k)
    have hp : (Nat.nth Nat.Prime n : ℝ) ≤ Nat.nth Nat.Prime (n + k) := by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right n k)
    rw [Nat.add_succ, pow_succ]
    linarith

/-- The original span target holds for every start and every prefix length. -/
theorem spanBound_proof : spanBound := by
  intro n k B hB
  have h := span_add_gapTail_le n k
  have hg : 0 ≤ gapTail (n + k) := tsum_nonneg fun j ↦ by positivity
  exact (by linarith : (Nat.nth Nat.Prime (n + k) : ℝ) - Nat.nth Nat.Prime n ≤
    2 ^ k * gapTail n).trans (mul_le_mul_of_nonneg_left hB (by positivity))

/-- A finite certificate that no allowable residue occurs strictly between each successive
pair of offsets, starting at `a`. -/
private def certifiedOffsets (W c a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => decide (∀ d : Fin b, a < d.val → ¬ (c + d.val).Coprime W) &&
      certifiedOffsets W c b bs

/-- Discounted average of the supplied offsets, with the last offset repeated forever. -/
private noncomputable def discountedOffsets (a : ℕ) : List ℕ → ℝ
  | [] => a
  | b :: bs => (a + discountedOffsets b bs) / 2

private theorem coprime_of_beyondFactors {W n i : ℕ} (h : beyondFactors W n) (hi : n ≤ i) :
    (Nat.nth Nat.Prime i).Coprime W := by
  refine (Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr fun hd ↦ ?_
  exact (not_lt_of_ge ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi))
    (h _ (Nat.prime_nth_prime i) hd)

private theorem discountedOffsets_le {W n : ℕ} (h : beyondFactors W n) (bs : List ℕ)
    {i a : ℕ} (hi : n ≤ i) (ha : Nat.nth Nat.Prime n + a ≤ Nat.nth Nat.Prime i)
    (hc : certifiedOffsets W (Nat.nth Nat.Prime n % W) a bs = true) :
    Nat.nth Nat.Prime n + discountedOffsets a bs ≤ primeTail i := by
  induction bs generalizing i a with
  | nil =>
    have h₀ : 0 ≤ gapTail i := tsum_nonneg fun j ↦ by positivity
    rw [gapTail_eq] at h₀
    have h₁ : (Nat.nth Nat.Prime n : ℝ) + a ≤ Nat.nth Nat.Prime i := by exact_mod_cast ha
    simpa only [discountedOffsets] using h₁.trans (by linarith)
  | cons b bs ih =>
    simp only [certifiedOffsets, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hstrict : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hb : Nat.nth Nat.Prime n + b ≤ Nat.nth Nat.Prime (i + 1) := by
      by_contra! hsmall
      let d := Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime n
      have hd : Nat.nth Nat.Prime n + d = Nat.nth Nat.Prime (i + 1) := by dsimp [d]; omega
      have hno := hc.1 ⟨d, by omega⟩ (by change a < d; omega)
      apply hno
      have hcop := coprime_of_beyondFactors h (i := i + 1) (by omega)
      change Nat.gcd _ _ = 1 at hcop ⊢
      rwa [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_add_mod, hd, ← Nat.gcd_rec, Nat.gcd_comm]
    have htail := ih (by omega : n ≤ i + 1) hb hc.2
    have h₁ : (Nat.nth Nat.Prime n : ℝ) + a ≤ Nat.nth Nat.Prime i := by exact_mod_cast ha
    have hrec := primeTail_succ i
    simp only [discountedOffsets]
    linarith

private theorem discountedOffsets_le_gapTail {W n : ℕ} (h : beyondFactors W n) (bs : List ℕ)
    (hc : certifiedOffsets W (Nat.nth Nat.Prime n % W) 0 bs = true) :
    discountedOffsets 0 bs ≤ gapTail n := by
  have hb := discountedOffsets_le h bs (le_refl n) (by simp : Nat.nth Nat.Prime n + 0 ≤ _) hc
  rw [gapTail_eq]
  linarith

/-- Finite coprime-offset certificates exclude the three classes for the actual prime gap tail. -/
theorem excludesThreeClasses_proof : excludesThreeClasses := by
  intro n hn hclass
  have hf : beyondFactors 210 n := by
    intro q hq hd
    change q ∣ 2 * 3 * 5 * 7 at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((h | h) | h) | h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  rcases hclass with hc | hc | hc
  · have h := discountedOffsets_le_gapTail hf [10, 12, 16, 18, 22, 28, 30, 36] (by rw [hc]; decide)
    norm_num [discountedOffsets] at h ⊢
    linarith
  · have h := discountedOffsets_le_gapTail hf [8, 14, 18, 24, 26] (by rw [hc]; decide)
    norm_num [discountedOffsets] at h ⊢
    linarith
  · have h := discountedOffsets_le_gapTail hf [10, 12, 22] (by rw [hc]; decide)
    norm_num [discountedOffsets] at h ⊢
    linarith

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.spanBound_proof
#print axioms RokickiConstant.GapWheelTargets.excludesThreeClasses_proof
