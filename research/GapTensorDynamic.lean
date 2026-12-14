/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapTensorPackets
import Mathlib.Data.Nat.Find

/-! # A slowly growing modulus on the same rational packet model -/

open Filter
namespace RokickiConstant.GapTensor
open ErdosResidueTargets GapCarry

/-- Invert the eventual cutoff for each fixed test. The selected rank is nondecreasing,
and the entire tail passes the test selected at its start. -/
private theorem diagonal_tests (P : ℕ → ℕ → Prop) (H : ∀ r, ∀ᶠ n in atTop, P r n) :
    ∃ L : ℕ → ℕ, Monotone L ∧ Tendsto L atTop atTop ∧
      ∀ᶠ n in atTop, ∀ s ≥ n, P (L n) s := by
  classical
  let Q (n r : ℕ) := ∀ s ≥ n, P r s
  let L (n : ℕ) := Nat.findGreatest (Q n) n
  have hm : Monotone L := fun _ _ h ↦
    Nat.findGreatest_mono (fun _ hr s hs ↦ hr s (h.trans hs)) h
  refine ⟨L,hm,tendsto_atTop.2 (fun r ↦ ?_),?_⟩
  · obtain ⟨v,hv⟩ := eventually_atTop.mp (H r)
    filter_upwards [eventually_ge_atTop (max r v)] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn)
      (fun s hs ↦ hv s ((le_max_right _ _).trans (hn.trans hs)))
  · obtain ⟨v,hv⟩ := eventually_atTop.mp (H 0)
    filter_upwards [eventually_ge_atTop v] with n hn
    exact Nat.findGreatest_spec (P := Q n) (Nat.zero_le n) (fun s hs ↦ hv s (hn.trans hs))

/-- For the same rational model, *every prescribed diverging cap* permits a slower
diverging exponent. All future positions and packets agree modulo the selected power of
two, whose size is at most the allowed displacement. -/
theorem exists_rational_dynamic_packet_model (N : ℕ) {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    ∃ (q : ℚ) (x : ℕ → ℕ), respects x 4 N h ∧ hasValue x q ∧
      (∀ n w, n+w < N → packetFor x n w = blockNumerator n w) ∧
      ∀ U : ℕ → ℕ, Tendsto U atTop atTop → ∃ L : ℕ → ℕ,
        Monotone L ∧ Tendsto L atTop atTop ∧ ∀ᶠ n in atTop, ∀ s ≥ n,
          L n ≤ U s ∧ 2^(L n) ≤ h s ∧ x s ≡ p s [MOD 2^(L n)] ∧
          ∀ w, packetFor x s w ≡ blockNumerator s w [MOD 2^(L n)] := by
  obtain ⟨q,x,hx,hq,hpre,hpack⟩ := exists_rational_packet_model N hh
  refine ⟨q,x,hx,hq,hpre,fun U hU ↦ diagonal_tests
    (fun r s ↦ r ≤ U s ∧ 2^r ≤ h s ∧ x s ≡ p s [MOD 2^r] ∧
      ∀ w, packetFor x s w ≡ blockNumerator s w [MOD 2^r]) (fun r ↦ ?_)⟩
  filter_upwards [hU.eventually_ge_atTop r,hh.eventually_ge_atTop (2^r),
    hx.2.2 (2^r) (by positivity),hpack (2^r) (by positivity)] with s ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

/-- The explicit sublogarithmic displacement allowance for the prime-like model. -/
noncomputable def sublogAllowance (n : ℕ) : ℕ := ⌊Real.sqrt (Real.log (p n))⌋₊

private theorem log_prime_tendsto : Tendsto (fun n ↦ Real.log (p n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop)

/-- The dynamic model can be specialized to this allowance at any prescribed prefix. -/
theorem sublogAllowance_tendsto : Tendsto sublogAllowance atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp log_prime_tendsto)

/-- The actual relative displacement tends to zero on every such completion. -/
theorem displacement_div_log_tendsto_zero {x : ℕ → ℕ} {M N : ℕ}
    (hx : respects x M N sublogAllowance) :
    Tendsto (fun n ↦ ((x n - p n : ℕ) : ℝ) / Real.log (p n)) atTop (nhds 0) := by
  apply squeeze_zero' (g := fun n ↦ (Real.sqrt (Real.log (p n)))⁻¹) _ _
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp log_prime_tendsto))
  · filter_upwards [log_prime_tendsto.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [log_prime_tendsto.eventually_gt_atTop 0] with n hn
    have hc := hx.2.1 n
    have hle : x n - p n ≤ sublogAllowance n := by omega
    have he := ((Nat.cast_le (α := ℝ)).mpr hle).trans
      (Nat.floor_le (Real.sqrt_nonneg (Real.log (p n))))
    rw [div_le_iff₀ hn]
    calc
      _ ≤ _ := he
      _ = _ := by
        have hp := Real.sqrt_pos.mpr hn
        field_simp
        nlinarith [Real.sq_sqrt hn.le]

/-- A termwise modulus strictly larger than the actual displacement forces equality. -/
theorem eventually_eq_of_displacement_lt_modulus {x y m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, x n ≡ y n [MOD m n])
    (hb : ∀ᶠ n in atTop, y n ≤ x n ∧ x n - y n < m n) : x =ᶠ[atTop] y := by
  filter_upwards [hm,hb] with n hn h
  apply hn.eq_of_abs_lt
  rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h.1))]
  omega

/-- Even if only the first gap of each packet is known modulo a varying modulus,
a modulus exceeding both neighboring displacements forces one constant translation. -/
theorem eventually_constant_displacement_of_gap_modulus {x y m : ℕ → ℕ}
    (hx : Monotone x) (hy : Monotone y) (hxy : ∀ n, y n ≤ x n)
    (hg : ∀ᶠ n in atTop, x (n+1)-x n ≡ y (n+1)-y n [MOD m n])
    (hb : ∀ᶠ n in atTop, x n-y n < m n ∧ x (n+1)-y (n+1) < m n) :
    ∃ a : ℕ, ∀ᶠ n in atTop, x n = y n+a := by
  have hs : ∀ᶠ n in atTop, x (n+1)-y (n+1) = x n-y n := by
    filter_upwards [hg,hb] with n hm h
    have h₁ : x n ≤ x (n+1) := hx (Nat.le_succ n)
    have h₂ : y n ≤ y (n+1) := hy (Nat.le_succ n)
    have h₃ := hxy n
    have h₄ := hxy (n+1)
    have ha := hm.add_right (x n - y n)
    have eq : x (n+1)-x n+(x n-y n) = y (n+1)-y n+(x (n+1)-y (n+1)) := by omega
    rw [eq, Nat.add_comm (y (n+1)-y n) (x (n+1)-y (n+1)),
      Nat.add_comm (y (n+1)-y n) (x n-y n)] at ha
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ ha) h.2 h.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨x N-y N,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  have hdiff : x n-y n = x N-y N := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (hN i hi).trans ih
  have := hxy n
  omega

end RokickiConstant.GapTensor
