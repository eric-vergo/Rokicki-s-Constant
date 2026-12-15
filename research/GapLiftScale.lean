/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCount

/-! # Compression just below the binary logarithm of the mean gap -/

open Filter Real Topology
namespace RokickiConstant.GapModel

noncomputable def liftWidth (d : ℝ) (n : ℕ) := ⌊log (log n) / d⌋₊ + 1

theorem loglog_grows : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem liftWidth_mono {d : ℝ} (hd : 0 < d) : Monotone (liftWidth d) := by
  intro i j hij
  by_cases hi : 1 < i
  · have hi' : 1 < (i:ℝ) := by exact_mod_cast hi
    exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right
      (log_le_log (log_pos hi') (log_le_log (by positivity) (Nat.cast_le.mpr hij))) hd.le))
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl|rfl <;> simp [liftWidth]

theorem lift_scale (B M : ℕ) {d : ℝ} (hd : log 2 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((B + M*2^(liftWidth d n) : ℕ):ℝ)*log (log n) ≤ δ*log n := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hd' := ht.trans hd
  let r := log 2 / d
  have hr : r < 1 := (div_lt_one hd').mpr hd
  have hv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1-r)
    (sub_pos.mpr hr)).comp loglog_grows
  have hw := hv.const_mul ((B:ℝ)+2*M)
  rw [mul_zero] at hw
  filter_upwards [hw.eventually (gt_mem_nhds hδ),loglog_grows.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with n hn hl hn'
  let y := log (log n)
  have hy : 0 ≤ y := zero_le_one.trans hl
  have hx : 0 < log n := log_pos (by exact_mod_cast hn')
  change (B+2*(M:ℝ))*(y^(1:ℝ) * exp (-(1-r)*y)) < δ at hn
  rw [rpow_one] at hn
  have hp : (2:ℝ)^⌊y/d⌋₊ ≤ exp (r*y) := by
    conv_lhs => rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul]
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ y/d)) ht.le).trans_eq
      (by unfold r; ring)
  have hh : 1 ≤ exp (r*y) := one_le_exp (by unfold r; positivity)
  change ((B + M*2^(⌊y/d⌋₊+1) : ℕ):ℝ)*y ≤ δ*log n
  push_cast
  rw [pow_succ]
  calc
    _ ≤ ((B:ℝ)+2*M)*exp (r*y)*y := by
      apply mul_le_mul_of_nonneg_right _ hy
      nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) M),
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) B)]
    _ = ((B:ℝ)+2*M)*(y*exp (-(1-r)*y))*exp y := by
      rw [show r*y = -(1-r)*y+y by ring,exp_add]; ring
    _ ≤ δ*log n := by
      have hz : exp y = log n := exp_log hx
      rw [hz]
      exact mul_le_mul_of_nonneg_right hn.le hx.le

/-- Scales whose worst permitted displacement is little-o of log n / log log n. -/
def liftBudget (L : ℕ → ℕ) : Prop :=
  ∀ B M : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ((B + M*2^(L n) : ℕ):ℝ)*log (log n) ≤ δ*log n

theorem plan_of_budget (M N : ℕ) (hm : 0 < M) {L : ℕ → ℕ}
    (hl : Monotone L) (hw : ∀ i, 0 < L i) (hs : liftBudget L) :
    ∃ P : LiftPlan M N, P.L = L := by
  obtain ⟨a,B,ha,hM,_,z,_,hp,hr,hz⟩ := liftBaseLaw_proof M N hm
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((hs B M 1 one_pos).and
    (loglog_grows.eventually_ge_atTop 1))
  let K := max a A
  let w := fun i ↦ if i ≤ K then primes i else z i
  -- Keep the original baseline through the new cutoff by rebuilding its prefix.
  have hle (i) : w i ≤ z i := by unfold w; split; exact (hp i).1; exact le_rfl
  refine ⟨⟨hm,K,B,ha.trans (le_max_left ..),hM.trans (le_max_left ..),w,?_,?_,?_,?_,
    L,hl,hw,?_⟩,rfl⟩
  · intro i hi; exact ite_eq_left hi
  · intro i; unfold w; split
    · exact ⟨le_rfl,Nat.le_add_right ..,.refl _⟩
    exact hp i
  · intro i hi
    have hk : a ≤ K := le_max_left ..
    exact (Nat.add_le_add_right (hle i) _).trans ((hr i (hk.trans hi)).trans
      (by unfold w; rw [ite_eq_right (by omega)]))
  · intro i hi
    unfold w at hi
    split at hi
    · contradiction
    exact hz i hi
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hA i ((le_max_right ..).trans hi)
    rw [one_mul] at h₁
    exact (le_mul_of_one_le_right (by positivity) h₂).trans h₁

theorem lift_plan (M N : ℕ) (hm : 0 < M) {d : ℝ} (hd : log 2 < d) :
    ∃ P : LiftPlan M N, P.L = liftWidth d := by
  exact plan_of_budget M N hm (liftWidth_mono ((log_pos (by norm_num)).trans hd))
    (fun _ ↦ Nat.succ_pos _) (fun B M _ ↦ lift_scale B M hd)

end RokickiConstant.GapModel
