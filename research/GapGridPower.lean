/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridShare

/-! # Sharpness under the uniform span bound on actual primes -/

open Filter Real Finset
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

lemma depthAt_mono {θ : ℝ} (ht : 0 ≤ θ) : Monotone (depthAt θ) := by
  intro i j hij
  by_cases hi : 1 < i
  · have h₁ : 1 < (i:ℝ) := by exact_mod_cast hi
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
    apply mul_le_mul_of_nonneg_left _ ht
    exact log_le_log (log_pos h₁) (log_le_log (by linarith) (Nat.cast_le.mpr hij))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [depthAt]

lemma no_failures {θ : ℝ} {x : ℕ → ℕ} (ht : 0 ≤ θ)
    (hp : ∀ i, x i ≡ primes i [MOD powerGrid θ i]) (n : ℕ) :
    failures x n (depthAt θ n) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact he ((hp i).of_dvd (dvd_mul_of_dvd_right
    (pow_dvd_pow 2 (depthAt_mono ht (mem_Ico.mp hi).1)) _))

lemma power_interval {θ : ℝ} (ht : 0 ≤ θ) (hu : θ < 1) (h : room (powerGrid θ)) :
    interval (powerGrid θ) (log 2/(1-θ)) := by
  have hm : Monotone (powerGrid θ) :=
    fun _ _ hij ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (depthAt_mono ht hij))
  refine powerLaw_proof _ hm (fun i ↦ by unfold powerGrid; positivity) h θ ht hu
    ⟨4,by norm_num,?_⟩
  filter_upwards [loglog_grows.eventually_ge_atTop 1] with i hi
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have he : (depthAt θ i:ℝ)*log 2 ≤ θ*log (log i) :=
    (le_div_iff₀ h₂).mp (Nat.floor_le
      (div_nonneg (mul_nonneg ht (zero_le_one.trans hi)) h₂.le))
  have hh : (2:ℝ)^depthAt θ i ≤ exp (θ*log (log i)) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    exact he
  unfold powerGrid
  push_cast
  exact mul_le_mul (le_mul_of_one_le_right (by norm_num) hi) hh (by positivity) (by positivity)

theorem powerExactLaw_proof : powerExactLaw := by
  intro θ ht hu h N
  obtain ⟨a,b,hab,hs⟩ := power_interval ht.le hu h N
  have ha : primeSeries ≤ a := by
    obtain ⟨_,_,_,hv,_,_,hy,_⟩ := hs a ⟨le_rfl,hab.le⟩
    exact (summable_primeSeries.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hv i)) (by positivity)) hy.summable).trans_eq hy.tsum_eq
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  have h₁ : c-primeSeries < b-primeSeries := by linarith
  obtain ⟨r,hr,hnd⟩ := exists_rat_off_grid h₁ 0
  refine ⟨c-primeSeries,b-primeSeries,by linarith,h₁,⟨r,hr,by simpa using hnd⟩,?_⟩
  rintro q ⟨hq,hq'⟩ hn
  obtain ⟨x,hx⟩ := hs (primeSeries+q) ⟨by linarith,by linarith⟩
  refine ⟨x,hx,?_,?_⟩
  · exact reading_eq (fun i ↦ (hx.2.2.2.1 i).of_dvd (dvd_mul_right ..))
  obtain ⟨hm,_,hv,hg,hb,hs',_,hw⟩ := hx
  have hi := frequent_between hm hv hs' (by simpa using hn)
    (hw (log 2/(1-θ)+1) (by linarith))
  have hy := raises_of_tiny hv (hi.mono fun _ h ↦ h.1) hb
  have hd := sub_pos.mpr hu
  refine tendsto_order.2 ⟨fun t hlt ↦ ?_,fun t hlt ↦ ?_⟩
  · obtain ⟨d,htd,hdt⟩ := exists_between hlt
    have hlo := tradeoffLaw_proof x _ hs' hy q (by ring) θ ht hu (d*(1-θ))
      ((lt_div_iff₀ hd).mp hdt)
    filter_upwards [hlo,eventually_gt_atTop 0] with n hL hn₀
    rw [no_failures ht.le hg,Nat.cast_zero,mul_zero,add_zero] at hL
    have hn : 0 < (n:ℝ) := by positivity
    apply htd.trans_le
    rw [le_div_iff₀ hn]
    apply le_of_mul_le_mul_left _ hd
    linarith only [hL]
  · obtain ⟨d,hd',hdt⟩ := exists_between hlt
    filter_upwards [hw d hd',eventually_gt_atTop 0] with n hL hn₀
    have hn : 0 < (n:ℝ) := by positivity
    exact (div_lt_iff₀ hn).mpr (hL.trans_lt (mul_lt_mul_of_pos_right hdt hn))

end RokickiConstant.GapModel.MovingMod
