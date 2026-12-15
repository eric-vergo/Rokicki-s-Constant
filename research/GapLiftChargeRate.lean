/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftCharge
import research.GapLiftBetween

/-! # The cost of a varying displacement ceiling -/

open Filter Finset Real
namespace RokickiConstant.GapModel

theorem width_le_shell : ∀ᶠ n : ℕ in atTop, criticalWidth (2*n) ≤ n := by
  obtain ⟨P,he⟩ := critical_plan 1 0 one_pos
  filter_upwards [eventually_ge_atTop P.A,eventually_gt_atTop 0] with n hn hp
  have ht := P.size (2*n) (by omega)
  rw [he] at ht
  have hl : log ((2*n:ℕ):ℝ) ≤ n := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))]
  exact Nat.lt_two_pow_self.le.trans (by
    rw [one_mul] at ht
    have := Nat.cast_le.mp (ht.trans hl)
    omega)

theorem tiny_short {H : ℕ → ℕ} (ht : tinyCap H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ b, (∀ i ∈ Ico n (2*n), H i ≤ b) ∧
      (shortCount b (3*n) : ℝ)*log (log n) ≤ ε*n := by
  obtain ⟨C,hC,hr⟩ := retries
  let δ := ε/C
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha⟩ := eventually_atTop.mp (ht (δ/2) (by positivity))
  filter_upwards [hr,critical_budget 0 1 δ hd,eventually_ge_atTop a,eventually_gt_atTop 1,
    loglog_grows.eventually_gt_atTop 0] with n hn hc hn' hp hy
  let b := ⌊δ*log n / log (log n)⌋₊
  have hx := log_pos (show 1 < (n:ℝ) by exact_mod_cast hp)
  have hb : 0 < b := by
    apply Nat.le_floor (a := δ*log n / log (log n)) (n := 1)
    rw [Nat.cast_one,le_div_iff₀ hy,one_mul]
    have hu : (1:ℝ) ≤ ((0+1*2^(criticalWidth n):ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 0+1*2^(criticalWidth n) from Nat.one_le_iff_ne_zero.mpr
        (by positivity))
    exact (le_mul_of_one_le_left hy.le hu).trans hc
  refine ⟨b,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hs := log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr h₁)
    have hv : log (i:ℝ) ≤ 2*log n := by
      have hpos : 0 < i := by omega
      refine (log_le_log (by positivity) (Nat.cast_le.mpr h₂.le)).trans ?_
      rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
      linarith [log_le_log (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ n by exact_mod_cast hp)]
    apply Nat.le_floor
    rw [le_div_iff₀ hy]
    refine (mul_le_mul_of_nonneg_left (log_le_log hx hs) (Nat.cast_nonneg _)).trans
      ((ha i (hn'.trans h₁)).trans ?_)
    nlinarith
  · have hm : (b:ℝ)*log (log n) ≤ δ*log n :=
      (le_div_iff₀ hy).mp (Nat.floor_le (by positivity : 0 ≤ δ*log n / log (log n)))
    apply le_of_mul_le_mul_right _ hx
    calc
      _ = (shortCount b (3*n):ℝ)*log n * log (log n) := by ring
      _ ≤ C*n*b*log (log n) := mul_le_mul_of_nonneg_right (hn b hb) hy.le
      _ = C*n*(b*log (log n)) := by ring
      _ ≤ C*n*(δ*log n) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by unfold δ; field_simp

theorem chargedRateLaw_proof : chargedRateLaw := by
  intro H x ht hi c hc
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  let δ := (c-d)/3
  have hδ : 0 < δ := by unfold δ; linarith
  filter_upwards [tiny_short ht hδ,width_le_shell,eventually_gt_atTop 1,critical_lower hd,
    loglog_grows.eventually_gt_atTop 0, critical_budget 0 1 δ hδ] with n hu hl hn hw hy hg
  obtain ⟨b,hb,hs⟩ := hu
  have h₁ : log (log n) ≤ δ*n := by
    have hm : (1:ℝ) ≤ ((0+1*2^(criticalWidth n):ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 0+1*2^(criticalWidth n) from Nat.one_le_iff_ne_zero.mpr
        (by positivity))
    exact (le_mul_of_one_le_left hy.le hm).trans (hg.trans
      (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) hδ.le))
  have h₂ : (edits x primes n:ℝ)*criticalWidth n ≤ n+(criticalWidth n:ℝ) +
      2*shortCount b (3*n)*criticalWidth n := by
    exact_mod_cast charge_count hi (by omega) hl hb
  have hL : 0 < (criticalWidth n:ℝ) := by exact_mod_cast critical_pos n
  apply le_of_mul_le_mul_right _ hL
  have hh := mul_le_mul_of_nonneg_right h₂ hy.le
  have hv := mul_le_mul_of_nonneg_right hs hL.le
  have hm := mul_le_mul_of_nonneg_right h₁ hL.le
  unfold δ at hv hm
  linarith only [hh,hv,hm,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]

theorem negligible_of_tiny {H x : ℕ → ℕ} (ht : tinyCap H)
    (h : ∀ i, primes i ≤ x i ∧ x i ≤ primes i + H i) : primeEditsNegligible x := by
  intro ε he
  filter_upwards [tiny_short ht he,loglog_grows.eventually_ge_atTop 0] with n hn hy
  obtain ⟨b,hb,hs⟩ := hn
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hy).trans hs
  refine card_le_card fun i hi ↦ ?_
  obtain ⟨hh,hd,hp⟩ := mem_filter.mp hi
  have := mem_Ico.mp hh
  have := next_prime_le (lt_of_le_of_ne (h i).1 hd.symm) hp
  have := (h i).2
  have := hb i hh
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold step; omega⟩

end RokickiConstant.GapModel
