/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModSchedule

/-! # Sparsity costs of failed blocks and baseline edits -/

open Filter Real
namespace RokickiConstant.GapModel
namespace MovingMod

private lemma log_double {i j : ℕ} (hi : 2 ≤ i) (hj : 0 < j) (h : j ≤ 2*i) :
    log j ≤ 2*log i := by
  refine (log_le_log (by positivity) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  linarith [log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ i by exact_mod_cast hi)]

lemma tiny_shift {H f : ℕ → ℕ} (hh : tinyCap H)
    (hf : ∀ᶠ i in atTop, i ≤ 2*f i ∧ f i ≤ 2*i) : tinyCap (fun i ↦ H (f i)) := by
  have ht : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hf,eventually_ge_atTop (2*j)] with i hi hj
    omega
  intro ε he
  have hg := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp ht
  filter_upwards [hf,eventually_ge_atTop 4,ht.eventually (hh (ε/4) (by positivity)),
    hg.eventually_ge_atTop 2] with i hi hn hh' hs
  change 2 ≤ log (f i) at hs
  have hu := log_double (by omega : 2 ≤ i) (by omega : 0 < f i) hi.2
  have hl := log_double (by omega : 2 ≤ f i) (by omega : 0 < i) hi.1
  have hw : log (log i) ≤ 2*log (log (f i)) := by
    have hp := log_pos (show (1:ℝ) < i by exact_mod_cast (show 1 < i by omega))
    have hm : log i ≤ log (f i)^2 := by nlinarith
    simpa using log_le_log hp hm
  linarith only [hh',mul_le_mul_of_nonneg_left hu he.le,
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (H (f i)))]

namespace Plan

variable {Q : ℕ → ℕ} {N : ℕ} {θ : ℝ} (P : Plan Q θ N)

noncomputable def charge (i : ℕ) := 4*P.H (i-1) + P.H (aim θ i)

lemma tiny_charge : tinyCap P.charge := by
  apply tiny_add
  · apply tiny_shift (H := fun i ↦ 4*P.H i) (f := fun i ↦ i-1)
    · intro ε he
      filter_upwards [P.tiny (ε/4) (by positivity)] with i hi
      push_cast
      linarith
    filter_upwards [eventually_ge_atTop 2] with i hi
    omega
  apply tiny_shift P.tiny
  filter_upwards [width_le_shell] with i hi
  have := (width_cap P.nonneg i).trans
    ((critical_mono (show i ≤ 2*i by omega)).trans hi)
  have := aim_ge P.lt i
  unfold aim at *
  omega

def exceptional (θ : ℝ) (H : ℕ → ℕ) (i : ℕ) : Prop :=
  step primes (i-1) ≤ H i ∨ step primes (aim θ i) ≤ H i

lemma ordinary {d : ℕ → ℕ} {i : ℕ} (hi : P.seq d i ≠ primes i)
    (he : ¬exceptional θ P.charge i) :
    ∃ j, P.last j = i ∧ P.last j = aim θ (P.edge j) := by
  have hz : base Q P.A i = primes i := by
    cases i with
    | zero => rfl
    | succ i =>
      rw [base]
      split
      · rfl
      rename_i hn
      push Not at hn
      have h := P.reserve i hn.1
      have := Nat.le_mul_of_pos_right (Q i) (by positivity : 0 < 2^width θ i)
      have := (baseline Q P.A i).1
      exfalso
      apply he
      left
      rw [charge,Nat.add_sub_cancel,step]
      omega
  have hm : i ∈ Set.range P.last := by
    by_contra h
    exact hi (by rw [seq,hz,P.extra_zero d h,add_zero])
  obtain ⟨j,rfl⟩ := hm
  refine ⟨j,rfl,?_⟩
  by_cases h : P.H (aim θ (P.edge j)) < step primes (aim θ (P.edge j))
  · exact ite_eq_left h
  have hv : P.last j = P.edge j := ite_eq_right h
  rw [hv] at he
  exact (he (Or.inr ((not_lt.mp h).trans (Nat.le_add_left ..)))).elim

lemma spacing (d : ℕ → ℕ) (i j : ℕ) (hi : P.seq d i ≠ primes i)
    (he : ¬exceptional θ P.charge i) (hj : P.seq d j ≠ primes j)
    (he' : ¬exceptional θ P.charge j) (hij : i < j) : i + width θ i ≤ j := by
  obtain ⟨u,rfl,_⟩ := P.ordinary hi he
  obtain ⟨v,rfl,hv⟩ := P.ordinary hj he'
  have huv := P.rising.monotone (show u+1 ≤ v from P.last_mono.lt_iff_lt.mp hij)
  rw [P.ends] at huv
  have := width_mono P.lt (show P.last u ≤ P.edge v by omega)
  unfold aim at hv
  omega

end Plan
end MovingMod

end RokickiConstant.GapModel
