/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxRate
import research.GapLiftWheel

/-! # Scheduling endpoint digits on the prime sequence -/

namespace RokickiConstant.GapModel
namespace Box

/-- Reserve B times the unit of displacement. This guarantees room for
a single digit even when an attempted long block ends at a short gap. -/
structure Route (B M N : ℕ) where
  big : 2 < B
  pos : 0 < M
  W : LiftWheel (B*M) N

namespace Route
variable {B M N : ℕ} (R : Route B M N)

noncomputable def unit (i : ℕ) := wheelMod M (R.W.idx i)

lemma unit_pos (i : ℕ) : 0 < R.unit i := Nat.mul_pos R.pos (Nat.factorial_pos _)

lemma unit_dvd {i j : ℕ} (h : i ≤ j) : R.unit i ∣ R.unit j :=
  mul_dvd_mul_left M (Nat.factorial_dvd_factorial (Nat.succ_le_succ (R.W.idx_mono h)))

lemma unit_eq (i : ℕ) : wheelMod (B*M) (R.W.idx i) = B * R.unit i := Nat.mul_assoc ..

lemma base_near (i : ℕ) : primes i ≤ R.W.base i ∧ R.W.base i ≤ primes i + R.W.cap i ∧
    R.W.base i ≡ primes i [MOD R.unit i] := by
  obtain ⟨hl,hu,hv⟩ := (R.W.active i).near i
  exact ⟨hl,hu.trans (Nat.add_le_add_left (Nat.le_add_right ..) _),
    hv.of_dvd (by rw [R.unit_eq]; exact dvd_mul_left ..)⟩

lemma base_room {i : ℕ} (hi : R.W.cut 0 ≤ i) :
    R.W.base i + B*R.unit i ≤ R.W.base (i+1) := by
  rw [← R.unit_eq]
  have hs := (R.W.active i).room i (R.W.above_cut hi)
  refine le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _) ?_
  refine hs.trans ?_
  rcases lt_or_eq_of_le (show i+1 ≤ R.W.cut (R.W.idx i+1) from R.W.below_next i) with h|h
  · rw [LiftWheel.base,LiftWheel.active,LiftWheel.active,
      R.W.at_stage ((R.W.above_cut hi).trans (Nat.le_succ i)) h]
  refine le_trans ?_ (R.base_near _).1
  rw [h]
  exact (R.W.joins _).2.1.le

noncomputable def stop (i : ℕ) :=
  if 2*R.W.cap (aim B i) < step primes (aim B i) then aim B i else i

lemma stops (i : ℕ) : i ≤ R.stop i ∧ R.stop i ≤ aim B i := by
  have := aim_ge B i
  unfold stop
  split <;> omega

noncomputable def edge : ℕ → ℕ
  | 0 => R.W.cut 0
  | j+1 => R.stop (edge j) + 1

lemma rising : StrictMono R.edge := strictMono_nat_of_lt_succ fun j ↦ by
  conv_rhs => rw [edge]
  exact Nat.lt_succ_of_le (R.stops _).1

lemma late (j : ℕ) : R.W.cut 0 ≤ R.edge j := R.rising.monotone (Nat.zero_le _)

noncomputable def last (j : ℕ) := R.stop (R.edge j)

lemma ends (j : ℕ) : R.edge (j+1) = R.last j + 1 := rfl

lemma last_mono : StrictMono R.last := by
  intro j k h
  have := R.rising (Nat.succ_lt_succ h)
  rw [R.ends,R.ends] at this
  omega

lemma last_late (j : ℕ) : R.W.cut 0 ≤ R.last j :=
  (R.late j).trans (R.stops _).1

lemma capacity (j : ℕ) :
    R.unit (R.last j)*B^(R.edge (j+1)-R.edge j) ≤ R.W.cap (R.last j) := by
  have hu := R.stops (R.edge j)
  change R.edge j ≤ R.last j ∧ R.last j ≤ aim B (R.edge j) at hu
  have hl : R.edge (j+1)-R.edge j ≤ width B (R.edge j) := by
    rw [R.ends]
    have := width_pos B (R.edge j)
    unfold aim at hu
    omega
  have hh := (Nat.pow_le_pow_right (by have := R.big; omega : 0 < B) hl).trans
    (width_pow B (R.edge j))
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (critical_mono hu.1)
  have he : (R.W.active (R.last j)).L = criticalWidth := (R.W.stage _).width
  unfold LiftWheel.cap LiftPlan.cap
  rw [he]
  refine le_trans ?_ (Nat.le_add_left ..)
  rw [R.unit_eq,Nat.mul_comm B (R.unit _),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left B hw))

noncomputable def plan : Plan B where
  edge := R.edge
  mono := R.rising
  amp j := R.unit (R.last j)
  pos _ := R.unit_pos _
  chain j := R.unit_dvd (R.last_mono j.lt_succ_self).le
  budget := by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) ?_
      (ErdosPrimeSeries.summable_primeSeries.comp_injective R.last_mono.injective)
    intro j
    rw [R.ends]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((R.capacity j).trans
      ((R.W.active _).cap_le (R.W.above_cut (R.last_late j))))) (by positivity)

end Route
end Box

end RokickiConstant.GapModel
