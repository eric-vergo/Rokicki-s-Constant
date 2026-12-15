/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModShell

/-! # Subcritical edits under a growing congruence realize a null set -/

open Filter Finset Real MeasureTheory Topology
namespace RokickiConstant.GapModel
namespace MovingMod
open LiftCount ErdosPrimeSeries

def regular (Q : ℕ → ℕ) (A c : ℝ) (m : ℕ) (q : ℚ) (x : ℕ → ℕ) : Prop :=
  partialRead x m = q ∧ ∀ i ≥ m, (near A x i ∧ x i ≡ primes i [MOD Q i]) ∧ few c x i

def slice (Q : ℕ → ℕ) (A c : ℝ) (m : ℕ) (q : ℚ) :=
  {y | ∃ x, regular Q A c m q x ∧ HasSum (term x) y}

private theorem double_prefix {Q : ℕ → ℕ} {A c b : ℝ} {m n : ℕ} {q : ℚ} (hm : m ≤ n)
    (hs : shellBound Q A c b n) (S : Finset ℝ) (hc : (S.card:ℝ) ≤ exp (b*n))
    (hu : ∀ x, regular Q A c m q x → partialRead x n ∈ S) :
    ∃ T : Finset ℝ, (T.card:ℝ) ≤ exp (b*((2*n:ℕ):ℝ)) ∧
      ∀ x, regular Q A c m q x → partialRead x (2*n) ∈ T := by
  classical
  obtain ⟨W,hw,hv⟩ := hs
  let F (v : Fin n → ℕ) :=
    ∑ i : Fin n, ((v i : ℝ) / 2^(n+i.val+1) - term primes (n+i))
  refine ⟨(S ×ˢ W).image fun p ↦ p.1 + F p.2,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    refine (mul_le_mul hc hw (by positivity) (by positivity)).trans_eq ?_
    rw [← exp_add]; push_cast; congr 1; ring
  intro x hx
  have hw' := hv x (fun i hi ↦ (hx.2 i (hm.trans hi)).1) (hx.2 n hm).2
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hu x hx,hw'⟩,?_⟩
  have hF : F (fun i ↦ x (n+i.val)) = ∑ i ∈ Ico n (2*n), delta x i := by
    rw [sum_Ico_eq_sum_range,show 2*n-n=n by omega,← Fin.sum_univ_eq_sum_range]
    rfl
  change partialRead x n + F _ = _
  rw [hF]
  exact sum_range_add_sum_Ico _ (by omega)

theorem prefixes {Q : ℕ → ℕ} {A c b : ℝ} {m : ℕ} (hb : 0 ≤ b)
    (h : ∀ i ≥ m, shellBound Q A c b i) (q : ℚ) (j : ℕ) :
    let n := 2^j*m
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ exp (b*n) ∧
      ∀ x, regular Q A c m q x → partialRead x n ∈ S := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨{(q:ℝ)},by simpa using one_le_exp (show 0 ≤ b*m by positivity),?_⟩
    exact fun x hx ↦ mem_singleton.mpr hx.1
  | succ j ih =>
    have hm : m ≤ 2^j*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc]
    obtain ⟨S,hc,hu⟩ := ih
    exact double_prefix hm (h _ hm) S hc hu

theorem volume_bound {Q : ℕ → ℕ} {A c b : ℝ} {m : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ b)
    (h : ∀ i ≥ m, shellBound Q A c b i) (q : ℚ) (j : ℕ) :
    let n := 2^j*m
    volume (slice Q A c m q) ≤ ENNReal.ofReal (exp (b*n) * (2*(A*(n+1)/2^n))) := by
  let n := 2^j*m
  let r : ℝ := A*(n+1)/2^n
  let I (z : ℝ) := Set.Icc (primeSeries+z-r) (primeSeries+z+r)
  have hm : m ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨S,hS,hs⟩ := prefixes hb h q j
  have hsub : slice Q A c m q ⊆ ⋃ z ∈ S, I z := by
    rintro y ⟨x,hx,hy⟩
    have hw : |y - primeSeries - partialRead x n| ≤ r :=
      tail_bound ha (fun i hi ↦ (hx.2 i (hm.trans hi)).1.1) hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hw
    exact Set.mem_iUnion₂.mpr ⟨_,hs x hx,by show _ ≤ y ∧ y ≤ _; constructor <;> linarith⟩
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S I)).trans ?_
  have hr (z : ℝ) : volume (I z) = ENNReal.ofReal (2*r) := by
    unfold I; rw [volume_Icc]; congr 1; ring
  simp only [hr, sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hS (by unfold r; positivity))

theorem volume_zero {Q : ℕ → ℕ} {A c b : ℝ} {m : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hl : b < log 2)
    (hm : 0 < m) (h : ∀ i ≥ m, shellBound Q A c b i) (q : ℚ) :
    volume (slice Q A c m q) = 0 := by
  let n := fun j : ℕ ↦ 2^j*m
  have ht : Tendsto (fun j ↦ (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f := fun j : ℕ ↦ 2^j) (fun _ ↦ Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have hv (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (log 2-b)
    (sub_pos.mpr hl)).comp ht
  have hw := ((hv 1).add (hv 0)).const_mul (2*A)
  rw [add_zero,mul_zero] at hw
  have hz := ENNReal.tendsto_ofReal hw
  rw [ENNReal.ofReal_zero] at hz
  apply le_bot_iff.mp
  apply ge_of_tendsto hz
  filter_upwards with j
  refine (volume_bound ha hb h q j).trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp only [Function.comp_def]
  rw [rpow_one,rpow_zero,show -(log 2-b)*(n j:ℝ) = b*n j - n j*log 2 by ring,
    exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  unfold n
  ring

theorem converseLaw_proof : converseLaw := by
  intro Q θ hθ ht hg c hc h
  rw [lt_div_iff₀ (by linarith)] at h
  rcases hθ.eq_or_lt with hθ|hθ
  · simp only [← hθ,sub_zero,mul_one] at h
    apply measure_mono_null _ (liftConverseLaw_proof c hc h)
    rintro y ⟨x,hx,_,hA,hE⟩
    exact ⟨x,hx,hA,hE⟩
  have hd : 0 < (log 2-c*(1-θ))/(c+1) := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt hθ (sub_lt_self θ hd))
  obtain ⟨hp,hgap⟩ := max_lt_iff.mp ha
  have hu := hat.trans ht
  have hh : θ-a < (log 2-c*(1-θ))/(c+1) := by linarith
  rw [lt_div_iff₀ (by positivity)] at hh
  obtain ⟨b,hb,hl⟩ := exists_between (show c*(1-a) < log 2 by nlinarith)
  have hs (k : ℕ) : ∀ᶠ n : ℕ in atTop, shellBound Q ((k:ℝ)+1) c b n :=
    shell_words (by positivity) hc hp hu hb (hg a hat)
  choose N hN using fun k ↦ eventually_atTop.mp (hs k)
  let U (k m : ℕ) (q : ℚ) := slice Q ((k:ℝ)+1) c (N k+m+1) q
  have hu : volume (⋃ k, ⋃ m, ⋃ q, U k m q) = 0 := by
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ measure_iUnion_null
      fun q ↦ volume_zero (by positivity) ((mul_nonneg hc (sub_nonneg.mpr hu.le)).trans hb.le) hl (by omega) ?_ q
    exact fun i hi ↦ hN k i (by omega)
  refine measure_mono_null ?_ hu
  rintro y ⟨x,hx,hxg,⟨A,ha,hA⟩,hE⟩
  obtain ⟨k,hk⟩ := exists_nat_gt A
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hA.and hxg).and hE)
  obtain ⟨q,hq⟩ := prefix_rat x (N k+m+1)
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr
    ⟨q,x,⟨hq,?_⟩,hx⟩⟩⟩
  intro i hi
  obtain ⟨⟨h₁,hcongr⟩,h₂⟩ := hm i (by omega)
  exact ⟨⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ i by omega)))),hcongr⟩,h₂⟩

end MovingMod

end RokickiConstant.GapModel
