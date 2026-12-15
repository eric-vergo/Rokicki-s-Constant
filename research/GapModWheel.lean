/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModWheelTargets

/-! # A staircase of moduli comparable to log log i -/

open Filter Finset Real
namespace RokickiConstant.GapModel
namespace MovingMod

def chosen (u : ℕ) := Nat.findGreatest (fun m ↦ wheel m ≤ u) u

lemma wheel_pos (m : ℕ) : 0 < wheel m := Nat.pos_of_ne_zero
  (lcm_ne_zero_iff.mpr fun _ _ ↦ Nat.succ_ne_zero _)

lemma wheel_dvd {m k : ℕ} (hm : 0 < m) (h : m ≤ k) : m ∣ wheel k := by
  have := dvd_lcm (f := fun i ↦ i+1) (mem_range.mpr (show m-1 < k by omega))
  rwa [Nat.sub_add_cancel hm] at this

def rounded (u : ℕ) := 4*(wheel (chosen u)*(u / wheel (chosen u) + 1))

lemma rounded_dvd {m u : ℕ} (hm : 0 < m) (h : wheel m ≤ u) : m ∣ rounded u := by
  have ht : m ≤ chosen u :=
    Nat.le_findGreatest ((Nat.le_of_dvd (wheel_pos _) (wheel_dvd hm le_rfl)).trans h) h
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (wheel_dvd hm ht) _) _

lemma rounded_bounds {u : ℕ} (hu : 0 < u) :
    4*u < rounded u ∧ rounded u ≤ 8*u := by
  have hh : wheel (chosen u) ≤ u :=
    Nat.findGreatest_spec (P := fun m ↦ wheel m ≤ u) (Nat.zero_le _) (by simpa [wheel])
  unfold rounded
  have ht := Nat.lt_mul_div_succ u (wheel_pos (chosen u))
  have := Nat.mul_div_le u (wheel (chosen u))
  rw [Nat.mul_succ] at ht ⊢
  omega

noncomputable def exponent (a : ℝ) (i : ℕ) :=
  Nat.log 2 ⌊2*a*log (log (max 2 i : ℕ))⌋₊

noncomputable def modulus (a : ℝ) (i : ℕ) := rounded (2^exponent a i)

lemma modulus_mono {a : ℝ} (ha : 0 < a) : Monotone (modulus a) := by
  intro i j hij
  have hm : (1:ℝ) < (max 2 i:ℕ) := by exact_mod_cast (show 1 < max 2 i by omega)
  have hh : exponent a i ≤ exponent a j := Nat.log_mono_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (log_le_log (log_pos hm) (log_le_log (by positivity)
      (Nat.cast_le.mpr (max_le_max_left 2 hij)))) (by positivity)))
  unfold modulus
  rcases eq_or_lt_of_le hh with h|h
  · rw [h]
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show exponent a i+1 ≤ exponent a j from h)
  rw [pow_succ] at ht
  have := rounded_bounds (u := 2^exponent a i) (by positivity)
  have := rounded_bounds (u := 2^exponent a j) (by positivity)
  omega

lemma modulus_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, a*log (log i) ≤ modulus a i ∧
      (modulus a i:ℝ) ≤ 16*a*log (log i) ∧
      ∀ m : ℕ, 0 < m → (wheel m:ℝ) ≤ a*log (log i) → m ∣ modulus a i := by
  filter_upwards [eventually_ge_atTop 2,loglog_grows.eventually_ge_atTop (1/(2*a))]
    with i hi hg
  let x := 2*a*log (log i)
  have hx : 1 ≤ x := by unfold x; rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hg
  have he : exponent a i = Nat.log 2 ⌊x⌋₊ := by rw [exponent,max_eq_right hi]
  let u := 2^exponent a i
  have hl : a*log (log i) ≤ u := by
    have h : ⌊x⌋₊ + 1 ≤ u*2 := by
      unfold u
      rw [he,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hh : x < ((u*2:ℕ):ℝ) := by
      have := Nat.cast_le (α := ℝ) |>.mpr h
      rw [Nat.cast_add,Nat.cast_one] at this
      exact (Nat.lt_floor_add_one x).trans_le this
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    unfold x at hh
    linarith
  have hu : (u:ℝ) ≤ x := by
    have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
    unfold u
    rw [he]
    exact (Nat.cast_le.mpr (Nat.pow_log_le_self _ (by omega : ⌊x⌋₊ ≠ 0))).trans
      (Nat.floor_le (by linarith))
  obtain ⟨h₀,h₁⟩ := rounded_bounds (u := u) (by unfold u; positivity)
  refine ⟨hl.trans (Nat.cast_le.mpr (by change u ≤ rounded u; omega)),?_,
    fun m hm hh ↦ rounded_dvd hm (Nat.cast_le.mp (hh.trans hl))⟩
  refine (Nat.cast_le.mpr h₁).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  unfold x at hu
  linarith

theorem wheelLaw_proof : wheelLaw := by
  obtain ⟨c,hc,h⟩ := benchmarkLaw_proof
  let a := c/16
  have ha : 0 < a := by unfold a; positivity
  have hv := modulus_bounds ha
  rw [show 16*a = c by unfold a; ring] at hv
  have hp (i : ℕ) : 0 < modulus a i :=
    lt_of_le_of_lt (Nat.zero_le _) (rounded_bounds (u := 2^exponent a i) (by positivity)).1
  have hi := (h _ (modulus_mono ha) hp (hv.mono fun _ ht ↦ ht.2.1)).2
  refine ⟨a,c,modulus a,ha,modulus_mono ha,fun i ↦ ⟨hp i,dvd_mul_right ..⟩,hv,hi,?_⟩
  intro N
  obtain ⟨q,x,hx,hl,hd,_⟩ := rational hi N
  have hf := hx.2.2.2.1
  refine ⟨q,x,hx,hl,hd,reading_eq (fun i ↦ (hf i).of_dvd (dvd_mul_right ..)),?_,
    frequent_between hx.1 hx.2.2.1 hx.2.2.2.2.2.1 hd (hx.2.2.2.2.2.2.2 (log 2+1) (by linarith))⟩
  intro m hm
  filter_upwards [hv,loglog_grows.eventually_ge_atTop (wheel m/a)] with i ht hg
  rw [div_le_iff₀ ha,mul_comm] at hg
  exact (hf i).of_dvd (ht.2.2 m hm hg)

end MovingMod

end RokickiConstant.GapModel
