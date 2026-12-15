/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapDenseLiftTargets
import research.GapBoundedChain

/-! # Reserving fixed congruence lifts at sparse cost -/

open Filter Finset
namespace RokickiConstant.GapModel
open ErdosMultiscale

private theorem wide_span (D : ℕ) : ∃ K : ℕ, 0 < K ∧
    ∀ᶠ n in atTop, primes n + D*K ≤ primes (n+K) := by
  obtain ⟨P, _, hp, hd⟩ := exists_dilute (D+1) 0
  refine ⟨P.totient, Nat.totient_pos.mpr hp, ?_⟩
  filter_upwards [primes_mono.tendsto_atTop.eventually (eventually_gt_atTop P)] with n hn
  by_contra! h
  have hl : D * P.totient ≤ P := by
    rw [mul_assoc, add_mul, one_mul] at hd
    omega
  have hu := slot_add_one_le_totient (P := P) (c := primes n) (n := n+P.totient)
    (primes_mono.monotone (Nat.le_add_right ..)) (h.trans_le (Nat.add_le_add_left hl _)) hn
  have hc : Nat.count Nat.Prime (primes n) = n :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  omega

private theorem span_defect {D K A : ℕ} (hk : 0 < K)
    (hw : ∀ n ≥ A, primes n + D*K ≤ primes (n+K))
    (i j : ℕ) (hj : A ≤ j) (hi : j ≤ i) :
    primes j + D*(i-j) ≤ primes i + D*K := by
  by_cases h : i-j ≤ K
  · exact Nat.add_le_add (primes_mono.monotone hi) (Nat.mul_le_mul_left D h)
  have hl := span_defect hk hw i (j+K) (by omega) (by omega)
  rw [show i-j = K + (i-(j+K)) by omega, Nat.mul_add, ← Nat.add_assoc]
  exact (Nat.add_le_add_right (hw j hj) _).trans hl
termination_by i-j

private noncomputable def base (M A : ℕ) : ℕ → ℕ
  | 0 => primes 0
  | i+1 =>
    if i < A ∨ base M A i + 2*M ≤ primes (i+1) then primes (i+1)
    else primes (i+1) + M*((base M A i + 2*M - primes (i+1))/M+1)

private theorem bound {M A i : ℕ} (h : A ≤ i) :
    ∃ j, A ≤ j ∧ j ≤ i ∧ base M A i ≤ primes j + (3*M)*(i-j) := by
  induction i with
  | zero => exact ⟨0,h,le_rfl,by simp [base]⟩
  | succ i ih =>
    rw [base]
    split
    · exact ⟨_,h,le_rfl, by simp⟩
    · rename_i hn
      push Not at hn
      obtain ⟨j,hj,hji,hb⟩ := ih hn.1
      refine ⟨j,hj,by omega,?_⟩
      rw [show i+1-j = i-j+1 by omega, Nat.mul_succ, Nat.mul_succ]
      have := Nat.mul_div_le (base M A i + 2*M - primes (i+1)) M
      omega

theorem liftBaseLaw_proof : liftBaseLaw := by
  intro M N hM
  obtain ⟨K,hk,hw⟩ := wide_span (3*M)
  obtain ⟨a,ha⟩ := eventually_atTop.mp hw
  let B := 3*M*K + 2*M
  let A := a+N+B
  have hp (i : ℕ) (hi : i ≤ A) : base M A i = primes i := by
    cases i with
    | zero => rfl
    | succ i => rw [base, ite_eq_left (Or.inl (by omega))]
  have hu (i : ℕ) : base M A i ≤ primes i + 3*M*K := by
    rcases le_total i A with h|h
    · rw [hp i h]; omega
    obtain ⟨j,hj,hi,hl⟩ := bound (M := M) h
    exact hl.trans (span_defect hk ha i j (by unfold A at hj; omega) hi)
  refine ⟨A,B,by unfold A; omega,by unfold A B; omega,by unfold A; omega,
    base M A,hp,?_,?_,?_⟩
  · intro i
    refine ⟨?_,(hu i).trans (Nat.add_le_add_left (by unfold B; omega) _),?_⟩
    · cases i with
      | zero => exact le_rfl
      | succ i => rw [base]; split <;> omega
    · cases i with
      | zero => exact Nat.ModEq.refl _
      | succ i => rw [base]; split <;> simp [Nat.ModEq, Nat.add_mod]
  · intro i hi
    conv_rhs => rw [base]
    split
    · rename_i h
      omega
    · have := Nat.lt_mul_div_succ (base M A i + 2*M - primes (i+1)) hM
      omega
  · intro i he
    have hi : primes (i+1) < base M A i + 2*M := by
      by_contra! h
      exact he (by rw [base,ite_eq_left (Or.inr h)])
    unfold step B
    have := hu i
    omega

end RokickiConstant.GapModel
