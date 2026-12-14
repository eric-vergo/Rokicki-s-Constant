/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SignedGridLoss
import research.SignedGridScale

/-! # Signed binary numerators at moving grids of small doubling order -/

open Filter Real Topology Finset
namespace RokickiConstant.Stammer

private theorem multiplier_le {n q P : ℕ} {c : ℝ} (hc : 0 < c)
    (hi : (oddPrime n:ℝ) / (2 * log (oddPrime n)) ≤ n)
    (hl : 1 ≤ log (oddPrime n)) (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q])
    (hs : (2/c) * log (oddPrime n)^8 * P < (oddPrime n:ℝ)^(1/6:ℝ)) :
    q ≤ 2^⌊c*n⌋₊ := by
  have hx : (1:ℝ) ≤ oddPrime n := by exact_mod_cast oddPrime_pos n
  have hlog := zero_lt_one.trans_le hl
  have hl' : log (oddPrime n) ≤ log (oddPrime n) ^ 8 := le_self_pow₀ hl (by decide)
  rw [div_le_iff₀ (by positivity)] at hi
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ 2/c)) (Nat.cast_nonneg P))
    (hs.trans_le ((rpow_le_self_of_one_le hx (by norm_num)).trans hi))
  field_simp at hh
  have hpow : 1 < (2:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have hd := (Nat.modEq_iff_dvd' hpow.le).mp hm.symm
  have hq : q ≤ 2^P := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  exact hq.trans (Nat.pow_le_pow_right (by decide) (Nat.le_floor (by linarith)))

private theorem exponent_bound {n N q t : ℕ} {ε y a W : ℝ}
    (hN : N ≤ n) (hq : 0 < q) (hq' : q ≤ 2^N) (he : 0 < ε)
    (hs : 3 * (N:ℝ) + (N+1) * t < ε * n)
    (hb : (2:ℝ)^(n-N) * (1 / 2^N) ≤
      |(2:ℝ)^n * (q * y) - a| * W * ((2:ℝ)/(1 / 2^N))^t) :
    1 / ((q:ℝ)*2^n)^ε < |y - a / (q*2^n)| * W := by
  have hD : 0 < (q:ℝ)*2^n := by positivity
  have heq : |(2:ℝ)^n * (q * y) - a| = ((q:ℝ)*2^n) * |y - a / (q*2^n)| := by
    nth_rw 1 [← abs_of_pos hD]
    rw [← abs_mul]
    congr 1
    field_simp
  rw [heq, mul_assoc ((q:ℝ)*2^n)] at hb
  by_contra! hu
  have hq₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (q:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hq'
  have hd := one_div_le_one_div_of_le (by positivity : 0 < ((2:ℝ)^n)^ε)
    (rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hq₀) he.le)
  have h := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hu.trans hd) hD.le) (by positivity))
  have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq₁ (by positivity)) (by positivity)) (by positivity))
  rw [div_div_eq_mul_div, div_one, ← pow_succ', ← pow_mul] at h'
  have hlt : (2:ℝ)^(N+n+(N+1)*t+N) < (2:ℝ)^(n-N) * ((2:ℝ)^n)^ε := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
      ← rpow_add (by norm_num)]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast [Nat.cast_sub hN]
    linarith
  rw [pow_add, pow_add, pow_add] at hlt
  field_simp at h'
  linarith

theorem signedGrid_of_proportional (h : proportionalGridLaw) : signedGridLaw := by
  intro q P hq ht t ε hε
  let c := min 1 (ε / (2 * ((t:ℝ) + 3)))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have hc'' : c * (2 * ((t:ℝ)+3)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,hh⟩ := h c hc
  obtain ⟨K,hK⟩ := eventually_atTop.mp hh
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    oddPrime_strictMono.tendsto_atTop)
  filter_upwards [hq, eventual_moving_cutoff ht hc hc' hC,
    eventual_moving_cutoff ht hc hc' (by positivity : 0 < 2/c),
    proportional_index_lower, hl.eventually_ge_atTop 1, hm.eventually_ge_atTop K,
    he.eventually_gt_atTop (2*t)] with n hq' hs hs' hi hl' hk he' s u v hst hu
  obtain ⟨hq₀,hp,hcong⟩ := hq'
  let N := ⌊c*n⌋₊
  have hN' : (N:ℝ) ≤ c*n := Nat.floor_le (by positivity)
  have hN : N ≤ n := by exact_mod_cast (hN'.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg n) hc'))
  have hq₁ := multiplier_le hc hi hl' hp hcong (hs' n hN le_rfl)
  have hex : 3 * (N:ℝ) + (N+1) * s.card < ε * n := by
    have h₁ := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hst)
      (show (0:ℝ) ≤ N+1 by positivity)
    linarith only [he', h₁, mul_le_mul_of_nonneg_right hc'' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hN' (show 0 ≤ (t:ℝ)+3 by positivity)]
  refine exponent_bound hN hq₀ hq₁ hε hex ?_
  refine signedGridLoss_proof n N _ _ hN (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num)) |>.trans_eq
      (one_div_one)) ?_ s u v hu
  intro k hk' hkn a
  have hk₀ : K ≤ k := (Nat.le_floor hk).trans hk'
  have hlower := hK k hk₀ (q n) (P n) hq₀ hp hcong (hs k hk' hkn) a
  rw [← mul_assoc, mul_comm ((2:ℝ)^k)]
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hlower
  exact pow_le_pow_right₀ (by norm_num) (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn) hc.le))

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.signedGrid_of_proportional
