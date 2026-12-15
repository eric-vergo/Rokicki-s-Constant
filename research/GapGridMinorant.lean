/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridUnionTargets

/-! # A common one-bit minorant for arbitrary divisibility witnesses -/

open Filter Real Finset
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount

noncomputable def level (C : ℝ) (i : ℕ) := ⌊log i / C⌋₊
noncomputable def minorant (C : ℝ) (i : ℕ) := Nat.log 2 (level C i)

lemma log_step (i : ℕ) : log i ≤ log (i+1) ∧ log (i+1) ≤ log i+1 := by
  by_cases hi : i = 0
  · simp [hi]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  refine ⟨log_le_log (by positivity) (by linarith),?_⟩
  have hh := log_le_log (by positivity : (0:ℝ) < i+1)
    (show (i:ℝ)+1 ≤ 2*i by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma level_step {C : ℝ} (hc : 1 ≤ C) (i : ℕ) :
    level C i ≤ level C (i+1) ∧ level C (i+1) ≤ level C i+1 := by
  have hp : 0 < C := by linarith
  have hn : 0 ≤ log i := by
    rcases i with _|i
    · simp
    exact log_nonneg (by exact_mod_cast Nat.succ_pos i)
  unfold level
  rw [Nat.cast_add,Nat.cast_one]
  obtain ⟨h₁,h₂⟩ := log_step i
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right h₁ hp.le),?_⟩
  rw [← Nat.floor_add_one (div_nonneg hn hp.le)]
  apply Nat.floor_mono
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem minorant_aligned (C : ℝ) (hc : 1 ≤ C) : aligned (minorant C) := by
  have hp : 0 < C := by linarith
  refine ⟨monotone_nat_of_le_succ fun i ↦ Nat.log_mono_right (level_step hc i).1,
    fun i ↦ ?_,2*C,by positivity,Eventually.of_forall fun i ↦ ?_⟩
  · unfold minorant
    refine (Nat.log_mono_right (level_step hc i).2).trans ?_
    by_cases h : level C i = 0
    · simp [h]
    rw [← Nat.log_mul_base (by decide : 1 < 2) h]
    exact Nat.log_mono_right (by omega)
  · have h : ((level C i:ℝ)+1) ≤ (2:ℝ)^(minorant C i+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (level C i)
    have ht : log i/C < (level C i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [pow_succ] at h
    have hu := (div_lt_iff₀ hp).mp (ht.trans_le h)
    unfold binaryGrid
    push_cast
    linarith

lemma minorant_le {C : ℝ} (hc : 1 ≤ C) {i e : ℕ} (h : log i ≤ C*(2:ℝ)^e) :
    minorant C i ≤ e := by
  have hp : 0 < C := by linarith
  have ht : log i/C ≤ (2:ℝ)^e := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  have hu : level C i ≤ 2^e := by
    rw [show (2:ℝ)^e = ((2^e:ℕ):ℝ) by simp] at ht
    simpa only [level,Nat.floor_natCast] using Nat.floor_mono ht
  exact (Nat.log_mono_right hu).trans (Nat.log_pow (by decide : 1 < 2) e).le

lemma flexible_uniform {x : ℕ → ℕ} {u : ℝ} (hx : flexible x u) :
    ∀ᶠ j : ℕ in atTop, realizes (minorant (j+1)) x u := by
  obtain ⟨hm,hs,ha,C,hc,h⟩ := hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with j hj
  refine ⟨hm,hs,?_,ha⟩
  filter_upwards [h] with i hi
  obtain ⟨e,he,hx⟩ := hi
  refine hx.of_dvd (pow_dvd_pow _ (minorant_le (by simp : (1:ℝ) ≤ j+1) ?_))
  change C ≤ (j:ℝ) at hj
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma aligned_flexible {a x : ℕ → ℕ} {u : ℝ} (ha : aligned a) (hx : realizes a x u) :
    flexible x u := by
  obtain ⟨_,_,C,hc,h⟩ := ha
  refine ⟨hx.1,hx.2.1,hx.2.2.2,C,hc,?_⟩
  filter_upwards [h,hx.2.2.1] with i hi hg
  exact ⟨a i,by simpa [binaryGrid] using hi,hg⟩

end MovingMod

end RokickiConstant.GapModel
