/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapChannelResponse

/-! # Activating an unbounded number of rows inside wheel slack -/

open Filter
namespace RokickiConstant.GapModel
namespace Channel

noncomputable def gate (s : ℕ) := (s+1).factorial * (budget s + 1)

structure Frame (M N : ℕ) where
  R : Box.Route 3 M N

namespace Frame

variable {M N : ℕ} (F : Frame M N)

noncomputable def start := max 1 (F.R.W.cut (gate 0))

noncomputable def level (i : ℕ) :=
  Nat.findGreatest (fun s ↦ width s ≤ i ∧ gate s ≤ F.R.W.idx i) i

lemma level_mono : Monotone F.level :=
  fun _ _ h ↦ Nat.findGreatest_mono (fun _ ha ↦ ⟨ha.1.trans h,ha.2.trans (F.R.W.idx_mono h)⟩) h

lemma level_grows : Tendsto F.level atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (width s),
    F.R.W.idx_grows.eventually_ge_atTop (gate s)] with i hi hw hg
  exact Nat.le_findGreatest hi ⟨hw,hg⟩

lemma level_ok {i : ℕ} (hi : F.start ≤ i) :
    width (F.level i) ≤ i ∧ gate (F.level i) ≤ F.R.W.idx i :=
  Nat.findGreatest_spec (P := fun s ↦ width s ≤ i ∧ gate s ≤ F.R.W.idx i) (Nat.zero_le _)
    ⟨(le_max_left ..).trans hi,F.R.W.le_idx ((le_max_right ..).trans hi)⟩

noncomputable def edge : ℕ → ℕ
  | 0 => F.start
  | j+1 => edge j + width (F.level (edge j))

noncomputable def stage (j : ℕ) := F.level (F.edge j)

lemma ends (j : ℕ) : F.edge (j+1) = F.edge j + width (F.stage j) := rfl

lemma rising : StrictMono F.edge := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [F.ends]
  exact Nat.lt_add_of_pos_right ((Nat.succ_pos _).trans_le (width_ge _))

lemma late (j : ℕ) : F.start ≤ F.edge j := F.rising.monotone (Nat.zero_le j)

lemma above {i : ℕ} (h : F.start ≤ i) : F.R.W.cut 0 ≤ i :=
  (F.R.W.cut_mono.monotone (Nat.zero_le (gate 0))).trans ((le_max_right ..).trans h)

lemma stage_mono : Monotone F.stage := F.level_mono.comp F.rising.monotone

lemma grows : Tendsto F.stage atTop atTop := F.level_grows.comp F.rising.tendsto_atTop

lemma span_limit (j : ℕ) : F.edge (j+1) ≤ 2*F.edge j := by
  have hh : width (F.stage j) ≤ F.edge j := (F.level_ok (F.late j)).1
  rw [F.ends]
  omega

noncomputable def index (i : ℕ) := Nat.findGreatest (fun j ↦ F.edge j ≤ i) i

lemma le_index {i j : ℕ} (hi : F.edge j ≤ i) : j ≤ F.index i :=
  Nat.le_findGreatest ((F.rising.id_le j).trans hi) hi

lemma index_lt (i : ℕ) : i < F.edge (F.index i+1) :=
  lt_of_not_ge fun h ↦ (Nat.lt_succ_self _).not_ge (F.le_index h)

lemma index_le {i : ℕ} (hi : F.start ≤ i) : F.edge (F.index i) ≤ i :=
  Nat.findGreatest_spec (P := fun j ↦ F.edge j ≤ i) (Nat.zero_le _) hi

lemma index_eq {j i : ℕ} (hi : i < width (F.stage j)) : F.index (F.edge j+i) = j := by
  have hl := F.late j
  have hh := F.index_le (hl.trans (Nat.le_add_right _ i))
  have hu : F.edge j+i < F.edge (j+1) := by rw [F.ends]; omega
  exact le_antisymm (Nat.le_of_lt_succ (F.rising.lt_iff_lt.mp (hh.trans_lt hu)))
    (F.le_index (Nat.le_add_right ..))

lemma index_grows : Tendsto F.index atTop atTop :=
  tendsto_atTop.2 fun j ↦ (eventually_ge_atTop (F.edge j)).mono fun _ h ↦ F.le_index h

noncomputable def amp (j : ℕ) := wheelMod M (F.stage j)

lemma amp_pos (j : ℕ) : 0 < F.amp j := Nat.mul_pos F.R.pos (Nat.factorial_pos _)

lemma amp_mono : Monotone F.amp :=
  fun _ _ h ↦ Nat.mul_le_mul_left M (Nat.factorial_le (Nat.succ_le_succ (F.stage_mono h)))

lemma room (j : ℕ) : F.amp j * budget (F.stage j) < F.R.unit (F.edge j) := by
  have h₁ : (F.stage j+1).factorial * budget (F.stage j) < gate (F.stage j) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.factorial_pos _)
  have h₂ : gate (F.stage j) ≤ F.R.W.idx (F.edge j) := (F.level_ok (F.late j)).2
  unfold amp Box.Route.unit wheelMod
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left
    (((h₁.trans_le h₂).trans (Nat.lt_succ_self _)).trans_le (Nat.self_le_factorial _)) F.R.pos

end Frame
end Channel

end RokickiConstant.GapModel
