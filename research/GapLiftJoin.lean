/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftSeam

/-! # The global modulus, output and ceiling agree with one plan per stage -/

open Filter Finset Real
namespace RokickiConstant.GapModel.LiftWheel

variable {M N : ℕ} (W : LiftWheel M N)

noncomputable def cut (j : ℕ) := (W.stage j).plan.A
noncomputable def idx (i : ℕ) := Nat.findGreatest (fun j ↦ W.cut j ≤ i) i

theorem cut_mono : StrictMono W.cut := strictMono_nat_of_lt_succ fun j ↦ (W.joins j).1

theorem idx_mono : Monotone W.idx :=
  fun _ _ h ↦ Nat.findGreatest_mono (fun _ hk ↦ hk.trans h) h

theorem le_idx {i j : ℕ} (h : W.cut j ≤ i) : j ≤ W.idx i :=
  Nat.le_findGreatest ((W.cut_mono.id_le j).trans h) h

theorem below_next (i : ℕ) : i < W.cut (W.idx i + 1) :=
  lt_of_not_ge fun h ↦ (Nat.lt_succ_self _).not_ge (W.le_idx h)

theorem above_cut {i : ℕ} (hi : W.cut 0 ≤ i) : W.cut (W.idx i) ≤ i :=
  Nat.findGreatest_spec (P := fun j ↦ W.cut j ≤ i) (Nat.zero_le _) hi

theorem at_stage {i j : ℕ} (hl : W.cut j ≤ i) (hu : i < W.cut (j+1)) : W.idx i = j := by
  have hm := W.above_cut ((W.cut_mono.monotone (Nat.zero_le j)).trans hl)
  exact le_antisymm (Nat.le_of_lt_succ (W.cut_mono.lt_iff_lt.mp (hm.trans_lt hu))) (W.le_idx hl)

theorem idx_grows : Tendsto W.idx atTop atTop :=
  tendsto_atTop.2 fun j ↦ (eventually_ge_atTop (W.cut j)).mono fun _ h ↦ W.le_idx h

noncomputable def active (i : ℕ) := (W.stage (W.idx i)).plan
noncomputable def output (d : ℕ → ℕ) (i : ℕ) := (W.active i).output d i
noncomputable def amp (i : ℕ) := (W.active i).amp i
noncomputable def base (i : ℕ) := (W.active i).z i
noncomputable def cap (i : ℕ) := (W.active i).cap i

theorem early {i : ℕ} (hi : i < W.cut 0) (d : ℕ → ℕ) :
    W.output d i = primes i ∧ W.base i = primes i ∧ W.amp i = 0 := by
  have hl : i < (W.active i).A :=
    hi.trans_le (W.cut_mono.monotone (Nat.zero_le _))
  simp [output,base,amp,LiftPlan.output,LiftPlan.amp,(W.active i).early_extra hl,
    (W.active i).early i hl.le,not_le.mpr hl]

theorem amplitude {i : ℕ} (hi : W.cut 0 ≤ i) : W.amp i = wheelMod M (W.idx i) :=
  ite_eq_left (W.above_cut hi)

theorem amp_mono : Monotone W.amp := by
  intro i j hij
  rcases lt_or_ge i (W.cut 0) with hi|hi
  · rw [(W.early hi (fun _ ↦ 0)).2.2]; exact Nat.zero_le _
  rw [W.amplitude hi,W.amplitude (hi.trans hij)]
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.add_le_add_right (W.idx_mono hij) 1))

theorem strict {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) : StrictMono (W.output d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hh : primes (i+1) ≤ W.output d (i+1) :=
    (((W.active _).properties hd).2.2.1 _).1
  rcases lt_or_ge i (W.cut 0) with hi|hi
  · rw [(W.early hi d).1]
    exact (primes_mono (Nat.lt_succ_self i)).trans_le hh
  have ha := W.above_cut hi
  have hb := W.below_next i
  rcases lt_or_eq_of_le (show i+1 ≤ W.cut (W.idx i+1) from hb) with h|h
  · change W.output d i < W.output d (i+1)
    rw [output,output,active,active,W.at_stage (ha.trans (Nat.le_succ i)) h]
    exact ((W.active i).properties hd).1 (Nat.lt_succ_self i)
  apply lt_of_lt_of_le _ hh
  have he : (W.active i).z (i+1) = primes (i+1) := by
    rw [h]
    exact (W.joins _).2.1
  exact ((W.active i).fits hd i ha).2.trans_eq he

theorem bound {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (i : ℕ) :
    primes i ≤ W.output d i ∧ W.output d i ≤ primes i + W.cap i ∧
    W.output d i ≡ primes i [MOD wheelMod M (W.idx i)] := by
  have hh := (((W.active i).properties hd).2.2.1 i)
  refine ⟨hh.1,?_,hh.2⟩
  rcases lt_or_ge i (W.cut 0) with hi|hi
  · rw [(W.early hi d).1]; exact Nat.le_add_right ..
  exact ((W.active i).fits hd _ (W.above_cut hi)).1

theorem tiny : tinyCap W.cap := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [W.idx_grows.eventually_ge_atTop k,eventually_ge_atTop (W.cut 0),
    eventually_gt_atTop 1] with i h hi hp
  have hh : 1/((W.idx i:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have ht := (div_lt_iff₀ he).mp hk
    nlinarith [(Nat.cast_le (α := ℝ)).mpr h]
  exact ((W.stage _).budget i (W.above_cut hi)).trans
    (mul_le_mul_of_nonneg_right hh (log_nonneg (by exact_mod_cast hp.le)))

end RokickiConstant.GapModel.LiftWheel
