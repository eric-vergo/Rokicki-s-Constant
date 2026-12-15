/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTauberTargets

/-! # Vanishing Abel averages against polynomial tests -/

open Filter Topology Polynomial
namespace RokickiConstant.Tauber

def testTerm (a : ℕ → ℝ) (f : ℝ → ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  a i * s^i * f (s^i)

private theorem power_test {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (h : Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 0))
    (n : ℕ) :
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (fun i ↦ a i * (s^(n+1))^i)) ∧
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * (s^(n+1))^i) (𝓝[<] 1) (𝓝 0) := by
  constructor
  · intro s hs hs'
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one
      (pow_nonneg hs _) (pow_lt_one₀ hs hs' (Nat.succ_ne_zero n)))
    intro i
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (ha i)
  · have hg : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s ∧ s < 1 :=
      by filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with s hs hs' using ⟨hs,hs'⟩
    have ht : Tendsto (fun s : ℝ ↦ s^(n+1)) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,hg.mono fun s hs ↦
        pow_lt_one₀ hs.1.le hs.2 (Nat.succ_ne_zero n)⟩
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)).pow (n+1)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hg,Metric.tendsto_nhds.mp (h.comp ht) ε hε] with s hs hh
    simp only [Function.comp_apply,Real.dist_eq,sub_zero,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hs.2.le),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le))] at hh ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (pow_le_of_le_one hs.1.le hs.2.le (Nat.succ_ne_zero n)) _) (abs_nonneg _)) hh

theorem polynomial_test {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (h : Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 0))
    (p : ℝ[X]) :
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (testTerm a (fun x ↦ p.eval x) s)) ∧
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, testTerm a (fun x ↦ p.eval x) s i) (𝓝[<] 1) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (s : ℝ) : testTerm a (fun x ↦ (p+q).eval x) s = fun i ↦
        testTerm a (fun x ↦ p.eval x) s i + testTerm a (fun x ↦ q.eval x) s i := by
      ext i
      simp [testTerm,mul_add]
    simp_rw [he]
    refine ⟨fun s hs hs' ↦ (hp.1 s hs hs').add (hq.1 s hs hs'),?_⟩
    have ht := hp.2.add hq.2
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with s hs' hs
    change 0 < s at hs
    rw [(hp.1 s hs.le hs').tsum_add (hq.1 s hs.le hs'),mul_add]
  | monomial n c =>
    have he (s : ℝ) : testTerm a (fun x ↦ (monomial n c).eval x) s = fun i ↦
        a i * (s^(n+1))^i * c := by
      ext i
      simp only [testTerm,eval_monomial, ← pow_mul]
      rw [Nat.mul_comm (n+1) i,Nat.mul_add,Nat.mul_one,pow_add]
      ring
    simp_rw [he]
    obtain ⟨hs,ht⟩ := power_test ha h n
    refine ⟨fun s h₁ h₂ ↦ (hs s h₁ h₂).mul_right c,?_⟩
    simpa only [tsum_mul_right,← mul_assoc,zero_mul] using ht.mul_const c

theorem continuous_test {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (h : Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 0))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, testTerm a f s i) (𝓝[<] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf (ε/2) (by positivity)
  obtain ⟨hS,hP⟩ := polynomial_test ha h p
  filter_upwards [Metric.tendsto_nhds.mp hP (ε/2) (by positivity),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hps hs' hs
  change 0 < s at hs
  change s < 1 at hs'
  have hg := (hasSum_geometric_of_lt_one hs.le hs').mul_left (ε/2)
  let P := testTerm a (fun x ↦ p.eval x) s
  let R := fun i ↦ testTerm a f s i - P i
  have hR (i : ℕ) : ‖R i‖ ≤ ε/2 * s^i := by
    dsimp [R,P,testTerm]
    rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ s^i by positivity),
      abs_sub_comm,mul_comm (ε/2)]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (ha i))
      (hp _ ⟨pow_nonneg hs.le _,pow_le_one₀ hs.le hs'.le⟩).le (abs_nonneg _) (by positivity)
  have hR' := Summable.of_norm_bounded hg.summable hR
  have he (i : ℕ) : testTerm a f s i = R i + P i := (sub_add_cancel _ _).symm
  have hb : |(1-s) * ∑' i, R i| ≤ ε/2 := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hs')]
    have hRn := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (R i)) hR hg.summable
    have hh := (norm_tsum_le_tsum_norm hRn).trans
      ((hRn.tsum_le_tsum hR hg.summable).trans_eq hg.tsum_eq)
    rw [Real.norm_eq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs'.le)).trans_eq
      (by have := sub_pos.mpr hs'; field_simp)
  rw [Real.dist_eq,sub_zero] at hps ⊢
  simp_rw [he]
  rw [hR'.tsum_add (show Summable P from hS s hs.le hs'),mul_add]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hb hps).trans_eq (add_halves _))

end RokickiConstant.Tauber
