/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridRateTargets

/-! # A finite edit bound for one rational target -/

open Filter Real Finset
namespace RokickiConstant.GapModel.MovingMod
open LiftCount ErdosPrimeSeries

/-- Each edit can interrupt at most L windows of length L. -/
lemma shell_cover {x : ℕ → ℕ} {n L : ℕ}
    (h : ∀ j ≥ n, j+L ≤ 2*n → ∃ i, j ≤ i ∧ i < j+L ∧ x i ≠ primes i) :
    n ≤ L*(edits x primes n + 1) := by
  let E := (Ico n (2*n)).filter fun i ↦ x i ≠ primes i
  let S := (range L ×ˢ E).image fun p ↦ p.2-p.1
  have hs : Ico n (2*n-L) ⊆ S := by
    intro j hj
    obtain ⟨hj,hk⟩ := mem_Ico.mp hj
    obtain ⟨i,hij,hil,hi⟩ := h j hj (by omega)
    exact mem_image.mpr ⟨(i-j,i),mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Ico.mpr (by omega),hi⟩⟩,by dsimp; omega⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Ico,card_product,card_range] at hc
  change n ≤ L*(E.card+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem shellCostLaw_proof : shellCostLaw := by
  intro x u hx r hr A ha n hn hb he
  let X := (r.den:ℝ)*A*(log (2*n)+1)
  have hpow (j k : ℕ) (hj : n ≤ j) (hk : j+k ≤ 2*n)
      (hs : ∀ i, j ≤ i → i < j+k → x i = primes i) : (2:ℝ)^k ≤ X := by
    have h := finiteQuietLaw_proof x u hx r hr A ha j k 1 (by omega)
      (one_dvd _) (by simp [Nat.ModEq,Nat.mod_one]) (fun i hi ↦ hb i (hj.trans hi)) he hs
    rw [Nat.cast_one,one_mul] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (log_le_log (by exact_mod_cast (show 0 < j+k by omega)) (by exact_mod_cast hk)) _) (by positivity)
  have hX : 1 ≤ X := by simpa using hpow n 0 le_rfl (by omega) (by intros; omega)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let L := ⌊log X/log 2⌋₊ + 1
  have hl : log X < L*log 2 := by
    rw [← div_lt_iff₀ h₂]
    simpa [L] using Nat.lt_floor_add_one (log X/log 2)
  have hu : (L:ℝ)*log 2 ≤ log X + log 2 := by
    have hf := (le_div_iff₀ h₂).mp (Nat.floor_le (div_nonneg (log_nonneg hX) h₂.le))
    simpa [L,add_mul] using add_le_add_left hf (log 2)
  have hc : n ≤ L*(edits x primes n+1) := by
    apply shell_cover
    intro j hj hk
    by_contra! hs
    have hv := log_le_log (by positivity) (hpow j L hj hk hs)
    rw [log_pow] at hv
    exact hl.not_ge hv
  calc
    _ ≤ ((L:ℝ)*(edits x primes n+1))*log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h₂.le
    _ = ((edits x primes n:ℝ)+1)*(L*log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end RokickiConstant.GapModel.MovingMod
