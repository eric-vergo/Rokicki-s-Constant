/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxCover

/-! # Logarithm of the product as a sharp threshold for positive area -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel
namespace Box
open LiftCount
namespace Cover

private lemma bound {b c : ℕ} {A r u : ℝ} {m : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha : 0 ≤ A) (hu : 0 ≤ u) (h : ∀ i ≥ m, shellBound A r u i) (q : ℚ × ℚ) (j : ℕ) :
    let n := 2^j*m
    volume (slice b c A r m q) ≤ ENNReal.ofReal
      (exp (u*n) * ((2*(A*(n+1)/(b:ℝ)^n)) * (2*(A*(n+1)/(c:ℝ)^n)))) := by
  let n := 2^j*m
  let rad (d : ℕ) := A*(n+1)/(d:ℝ)^n
  let I (d : ℕ) (z : ℝ) := Set.Icc (center d+z-rad d) (center d+z+rad d)
  let D (p : ℝ × ℝ) := I b p.1 ×ˢ I c p.2
  have hm : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨S,hS,hs⟩ := prefixes b c hu h q j
  have hsub : slice b c A r m q ⊆ ⋃ p ∈ S, D p := by
    rintro ⟨x,y⟩ ⟨z,hz,hx,hy⟩
    have ht {d : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : HasSum (entry d z) w) :
        w ∈ I d (part d z n) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (tail hd ha (fun i hi ↦ (hz.2 i (hm.trans hi)).1) hw)
      change center d + part d z n - rad d ≤ w ∧ w ≤ center d + part d z n + rad d
      unfold rad
      constructor <;> linarith
    exact Set.mem_iUnion₂.mpr ⟨_,hs z hz,ht hb hx,ht hc hy⟩
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S D)).trans ?_
  have hr (d z) : volume (I d z) = ENNReal.ofReal (2*rad d) := by
    unfold I; rw [volume_Icc]; congr 1; ring
  have hD (p) : volume (D p) = ENNReal.ofReal ((2*rad b)*(2*rad c)) := by
    unfold D
    rw [Measure.volume_eq_prod,Measure.prod_prod,hr,hr,← ENNReal.ofReal_mul (by unfold rad; positivity)]
  simp only [hD,sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hS (by unfold rad; positivity))

lemma null {b c : ℕ} {A r u : ℝ} {m : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha : 0 ≤ A) (hu : 0 ≤ u) (hl : u < log ((b:ℝ)*c))
    (hm : 0 < m) (h : ∀ i ≥ m, shellBound A r u i) (q : ℚ × ℚ) :
    volume (slice b c A r m q) = 0 := by
  let n := fun j : ℕ ↦ 2^j*m
  have ht : Tendsto (fun j ↦ (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f := fun j : ℕ ↦ 2^j) (fun _ ↦ Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have hv (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (log ((b:ℝ)*c)-u)
    (sub_pos.mpr hl)).comp ht
  have hw := (((hv 2).add ((hv 1).const_mul 2)).add (hv 0)).const_mul (4*A^2)
  simp only [mul_zero,add_zero] at hw
  have hz := ENNReal.tendsto_ofReal hw
  rw [ENNReal.ofReal_zero] at hz
  apply le_bot_iff.mp
  apply ge_of_tendsto hz
  filter_upwards with j
  refine (bound hb hc ha hu h q j).trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp only [Function.comp_def]
  rw [rpow_two,rpow_one,rpow_zero,
    show -(log ((b:ℝ)*c)-u)*(n j:ℝ) = u*n j - n j*log ((b:ℝ)*c) by ring,
    exp_sub,exp_nat_mul,exp_log (by positivity : (0:ℝ) < b*c),mul_pow]
  unfold n
  ring

end Cover

theorem volumeLaw_proof : volumeLaw := by
  intro b c hb hc r hr h
  obtain ⟨u,hu,hl⟩ := exists_between h
  have hs (k : ℕ) : ∀ᶠ n : ℕ in atTop, shellBound ((k:ℝ)+1) r u n :=
    shell_words (by positivity) hr hu
  choose N hN using fun k ↦ eventually_atTop.mp (hs k)
  let U (k m : ℕ) (q : ℚ × ℚ) := Cover.slice b c ((k:ℝ)+1) r (N k+m+1) q
  have hz : volume (⋃ k, ⋃ m, ⋃ q, U k m q) = 0 := by
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ measure_iUnion_null
      fun q ↦ Cover.null hb hc (by positivity) (hr.trans hu.le) hl (by omega) ?_ q
    exact fun i hi ↦ hN k i (by omega)
  refine measure_mono_null ?_ hz
  rintro p ⟨x,hx,hy,⟨A,ha,hA⟩,hE⟩
  obtain ⟨k,hk⟩ := exists_nat_gt A
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hA.and hE)
  obtain ⟨q,hq⟩ := Cover.part_rat b x (N k+m+1)
  obtain ⟨t,ht⟩ := Cover.part_rat c x (N k+m+1)
  refine Set.mem_iUnion₂.mpr ⟨k,m,Set.mem_iUnion.mpr
    ⟨(q,t),x,⟨Prod.ext hq ht,?_⟩,hx,hy⟩⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := hm i (by omega)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))),h₂⟩

end Box

end RokickiConstant.GapModel
