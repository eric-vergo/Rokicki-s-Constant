/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBilateralPredecessor
import research.CrossBaseBilateralCompression
import research.CrossBaseSparseCoding
import research.CrossBaseIrrationalityTargets

/-! # Irrationality of the sum and difference of the binary and base-four prime values -/

open Real

namespace RokickiConstant.CrossBase

private def states (H : ℕ) : Set ℝ := {x | x ∈ Set.Ico 0 1 ∧
  (∃ a : ℤ, (2 ^ H - 1) * x = a) ∧ Bilateral (phaseTails rokickiDigit H H) x}

private theorem finite_states {H : ℕ} (hH : 0 < H) : (states H).Finite := by
  have hp : (1 : ℝ) < 2 ^ H := one_lt_pow₀ (by norm_num) hH.ne'
  refine ((Set.finite_Icc (0 : ℤ) (2 ^ H)).image (fun a : ℤ ↦ (a : ℝ) / (2 ^ H - 1))).subset ?_
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨a, ha⟩, -⟩
  refine ⟨a, ⟨?_, ?_⟩, (div_eq_iff (by linarith)).mpr (by linarith)⟩
  · exact_mod_cast (show (0 : ℝ) ≤ a by rw [← ha]; positivity)
  · exact_mod_cast (show (a : ℝ) ≤ 2 ^ H by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hx₁)])

private def step (H : ℕ) (c : ℝ) (s : ℤ) (v x : ℝ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ j, w j ≤ 1) ∧ Function.Periodic w H ∧ binaryTail w 0 = v ∧
    IntCongr x (c + s * expansionTail 4 w 0)

private theorem step_functional {H : ℕ} {c v x x' : ℝ} {s : ℤ} (hH : 0 < H)
    (hv : v ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ico 0 1) (hx' : x' ∈ Set.Ico 0 1)
    (h : step H c s v x) (h' : step H c s v x') : x = x' := by
  obtain ⟨w, hw, hp, he, m, hm⟩ := h
  obtain ⟨w', hw', -, he', m', hm'⟩ := h'
  have heq := sparseTail_eq_of_binaryTail_eq_of_periodic (b := 4) (by decide) hH hw hw' hp
    (he ▸ hv) (he.trans he'.symm)
  rw [heq] at hm
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hx₀', hx₁'⟩ := hx'
  have ha : m < m' + 1 := by exact_mod_cast (show (m : ℝ) < m' + 1 by linarith)
  have hb : m' < m + 1 := by exact_mod_cast (show (m' : ℝ) < m + 1 by linarith)
  have hmm : m = m' := by omega
  rw [hmm] at hm
  linarith

private theorem exists_step {r : ℚ} {s : ℤ} {H : ℕ} {c x : ℝ} (hH : 0 < H)
    (hs : s = 1 ∨ s = -1) (hr : rokickiConstant = r + s * rokickiConstantBase 4)
    (hg : ∃ a : ℤ, (2 ^ H - 1) * c = a)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) (hx : x ∈ states H) :
    ∃ v ∈ states H, v ∈ Set.Ioo 0 1 ∧ step H c s v x := by
  obtain ⟨-, ⟨a, ha⟩, hb⟩ := hx
  obtain ⟨y, -, ⟨m, hm⟩, hy⟩ := exists_bilateral_sparse_predecessor hs hr hc ⟨a, ha⟩ hb
  obtain ⟨d, hd⟩ := hg
  have hint : ∃ z : ℤ, ((4 : ℝ) ^ H - 1) * y = z := by
    have hpow : (4 : ℝ) ^ H = (2 ^ H) ^ 2 := by
      rw [sq, ← mul_pow]; norm_num
    have h₁ : (2 ^ H - 1) * ((s : ℝ) * y) = (a : ℝ) - d - (2 ^ H - 1) * m := by
      linear_combination ha - hd - ((2 : ℝ) ^ H - 1) * hm
    refine ⟨s * (2 ^ H + 1) * (a - d - (2 ^ H - 1) * m), ?_⟩
    rcases hs with rfl | rfl <;> push_cast at * <;> rw [hpow] <;>
      first | linear_combination ((2 : ℝ) ^ H + 1) * h₁ | linear_combination -((2 : ℝ) ^ H + 1) * h₁
  obtain ⟨z, hz⟩ := hint
  obtain ⟨w, hw, hp, he, q, hq⟩ := exists_periodic_sparseWord_of_grid
    (by decide : 3 ≤ 4) hH rokickiDigit_le_one hy.mem_closure hz
  rw [← he] at hy
  have hbil := bilateral_binaryTail_image_of_sparseTail_image (by decide : 3 ≤ 4)
    rokickiDigit_le_one hw binaryTail_rokickiDigit_mem_Ioo _ hy
  obtain ⟨⟨_, ⟨l, -, rfl⟩, -, hl⟩, ⟨_, ⟨u, -, rfl⟩, hu, -⟩⟩ := hbil 1 one_pos
  have hwin : binaryTail w 0 ∈ Set.Ioo 0 1 :=
    ⟨(binaryTail_rokickiDigit_pos l).trans hl, hu.trans (binaryTail_rokickiDigit_lt_one u)⟩
  refine ⟨_, ⟨⟨hwin.1.le, hwin.2⟩, ⟨q, by exact_mod_cast hq⟩, hbil.mono ?_⟩,
    hwin, w, hw, hp, rfl, m, by rwa [he]⟩
  rintro _ ⟨n, ⟨hn, hdiv⟩, rfl⟩
  exact ⟨n, hn, hdiv, 0, by simp⟩

private theorem no_signed_rational (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    rokickiConstant ≠ r + s * rokickiConstantBase 4 := by
  classical
  intro hr
  obtain ⟨H, hH, c, hg, hc⟩ := rationalPhase_proof r
  let U := states H ∩ Set.Ioo 0 1
  have hzero : (0 : ℝ) ∈ states H :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩, bilateral_zero_phaseTails_of_runs h₀ h₁ hH H⟩
  have hproper : U ⊂ states H := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, by
    intro he
    have : (0 : ℝ) ∈ U := he ▸ hzero
    exact lt_irrefl _ this.2.1⟩
  let f (v : ℝ) : ℝ := if h : ∃ x ∈ states H, step H c s v x then h.choose else 0
  apply not_subset_image_of_ssubset (finite_states hH) hproper f
  intro x hx
  obtain ⟨v, hv, hin, hstep⟩ := exists_step hH hs hr hg hc hx
  refine ⟨v, ⟨hv, hin⟩, ?_⟩
  have hex : ∃ x ∈ states H, step H c s v x := ⟨x, hx, hstep⟩
  dsimp only [f]
  simp only [hex, ↓reduceDIte]
  exact step_functional hH hin hex.choose_spec.1.1 hx.1 hex.choose_spec.2 hstep

/-- Arbitrarily long prime runs of the two odd residues modulo four suffice for
irrationality of both the sum and the difference. -/
theorem binaryBaseFourIrrationality_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : binaryBaseFourIrrationality := by
  constructor
  · rintro ⟨r, hr⟩
    apply no_signed_rational h₀ h₁ r (s := -1) (Or.inr rfl)
    push_cast
    linarith
  · rintro ⟨r, hr⟩
    apply no_signed_rational h₀ h₁ r (s := 1) (Or.inl rfl)
    push_cast
    linarith

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.binaryBaseFourIrrationality_of_runs
