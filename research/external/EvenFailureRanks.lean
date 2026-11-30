/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValuesTargets

/-! # Relative rank laws for joint higher and quadratic first failures -/

open Filter Finset RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.EvenPowerRanks

/-- Unit s-th powers of the t-th odd prime modulo P. -/
def unitPower (s t P : ℕ) : Prop := ¬ P ∣ oddPrime t ∧ ∃ a : ZMod P, a^s = oddPrime t

/-- The first t odd primes survive the positive power test. -/
def survives (s t P : ℕ) : Prop := ∀ i : Fin t, unitPower s i P

/-- After t successful higher-power tests, the next odd prime is a nonsquare. -/
def rankFailure (s t P : ℕ) : Prop :=
  survives s t P ∧ (¬ P ∣ oddPrime t) ∧ ¬ ∃ a : ZMod P, a^2 = oddPrime t

/-- On the specified eligible population each positive test has relative
density the reciprocal of its exponent. -/
def PositiveLaw (E : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ {n : ℕ} (e : Fin n → ℕ), (∀ i, e i ∣ b) →
    HasDensity E (fun P ↦ ∀ i, unitPower (e i) i P) ((∏ i, (e i : ℝ))⁻¹)

private def appendTest {t : ℕ} (s last : ℕ) (i : Fin (t+1)) := if i = Fin.last t then last else s

private theorem append_limit {E : ℕ → Prop} {b t : ℕ} (H : PositiveLaw E b) (s last : ℕ)
    (hs : s ∣ b) (hl : last ∣ b) :
    HasDensity E (fun P ↦ survives s t P ∧ unitPower last t P)
      ((s : ℝ)⁻¹^t * (last : ℝ)⁻¹) := by
  have h := H (appendTest (t := t) s last) (fun i ↦ by
    unfold appendTest; split <;> assumption)
  have he : (fun P ↦ ∀ i : Fin (t+1), unitPower (appendTest s last i) i P) =
      (fun P ↦ survives s t P ∧ unitPower last t P) := by
    funext P
    simp [Fin.forall_fin_succ',appendTest,survives]
  rw [he,Fin.prod_univ_castSucc] at h
  simpa [appendTest,mul_comm] using h

theorem isSquare_of_unitPower {s t P : ℕ} (hs : 2 ∣ s) (h : unitPower s t P) :
    ∃ a : ZMod P, a^2 = oddPrime t := by
  obtain ⟨_,a,ha⟩ := h
  obtain ⟨j,rfl⟩ := hs
  exact ⟨a^j,by rwa [← pow_mul, Nat.mul_comm]⟩

private theorem rank_failure_density {E : ℕ → Prop} {b : ℕ} (H : PositiveLaw E b) (s t : ℕ)
    (hs : s ∣ b) (hk : 2 ∣ b) :
    HasDensity E (rankFailure s t) ((s : ℝ)⁻¹^t * (1/2)) := by
  have hd := RelativePrimeDensity.density_diff E
    (A := fun P ↦ survives s t P ∧ unitPower 1 t P)
    (B := fun P ↦ survives s t P ∧ unitPower 2 t P)
    (fun P h ↦ ⟨h.1,h.2.1,(oddPrime t : ZMod P),by simp⟩) (append_limit H s 1 hs (one_dvd _))
    (append_limit H s 2 hs hk)
  have eq : (fun P ↦ (survives s t P ∧ unitPower 1 t P) ∧ ¬ (survives s t P ∧ unitPower 2 t P)) =
      rankFailure s t := by
    funext P
    simp [unitPower,rankFailure]; tauto
  rw [eq] at hd
  convert hd using 1
  ring

/-- Exact relative mass of selected ranks, with an exponential bound on the unseen ranks. -/
theorem rank_failure_union {E : ℕ → Prop} {b : ℕ} (H : PositiveLaw E b) (s : ℕ)
    (hpos : 1 < s) (heven : 2 ∣ s) (hs : s ∣ b) (A : ℕ → Prop) [DecidablePred A] :
    HasDensity E (fun P ↦ ∃ t, A t ∧ rankFailure s t P)
      (∑' t, if A t then (s : ℝ)⁻¹^t * (1/2) else 0) := by
  have hb : 1 < (s : ℝ) := by exact_mod_cast hpos
  have hr : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  apply RelativePrimeDensity.density_rank_union E
      (survivor := survives s) (error := fun N ↦ (s : ℝ)⁻¹^N)
      (fun hr ht hlt ↦ hr.2.2 (isSquare_of_unitPower heven (ht.1 ⟨_,hlt⟩)))
      (fun hNt ht i ↦ ht.1 ⟨i,i.isLt.trans_le hNt⟩)
      (fun t ↦ rank_failure_density H s t hs (heven.trans hs))
  · intro N
    change HasDensity _ (fun P ↦ ∀ i : Fin N, unitPower s i P) _
    simpa using H (fun _ : Fin N ↦ s) (fun _ ↦ hs)
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  · intro t; positivity
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_right _

end RokickiConstant.EvenPowerRanks
