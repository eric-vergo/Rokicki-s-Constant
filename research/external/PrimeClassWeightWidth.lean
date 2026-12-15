/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassPacket

/-! # An auxiliary packet with room for the reciprocal diagonal loss -/

open Filter Finset Real
namespace RokickiConstant.PrimeClass

theorem width_packet (q : ℕ) [NeZero q] (D A : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
    ∃ H R : ℕ, ∃ S : Finset ℕ, 0 < H ∧ H ≤ n ∧ (H:ℝ) ≤ (log n)^(2*A+4) ∧
      (R:ℝ) ≤ (log n)^(2*(2*A+5)+2) ∧ 16 * (q:ℝ) * R^4 * H ≤ n ∧
      1 ≤ 4 * log n * mass S ∧
      (∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ 8*D*H < ℓ ∧ ℓ ≤ R) ∧
      ∀ P : ℕ, (P:ℝ) ≤ (log n)^A → 40000*(log n)^3*((D:ℝ)*P)^2 ≤ H := by
  filter_upwards [packetLaw_proof q (2*A+4) (by omega),packetLaw_proof q (2*A+5) (by omega),
    log_top.eventually_ge_atTop (80000*(D:ℝ)^2),log_top.eventually_ge_atTop (2*(D:ℝ))]
    with n h₀ h₁ hl hl'
  have hL : 0 < log n := lt_of_lt_of_le (by positivity) hl'
  obtain ⟨H,_,_,hH,hN,hu,hv,_⟩ := h₀
  obtain ⟨T,R,S,_,_,_,ht,hR,hb,hm,hs⟩ := h₁
  have hT : D*H ≤ T := by
    rw [show 2*A+5 = (2*A+4)+1 by omega,pow_succ] at ht
    have hd : (D:ℝ)*H ≤ T := by
      linarith only [ht,mul_le_mul hu hl' (by positivity) (by positivity)]
    exact_mod_cast hd
  refine ⟨H,R,S,hH,hN,hu,hR,le_trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left H hD).trans hT))
      (by positivity)) hb,hm,?_,?_⟩
  · intro ℓ hℓ
    obtain ⟨hp,hq,hw,h'⟩ := hs ℓ hℓ
    exact ⟨hp,hq,by rw [mul_assoc]; omega,h'⟩
  intro P hp
  rw [pow_add,mul_comm 2 A,pow_mul] at hv
  rw [mul_pow]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg P) hp 2
  linarith only [hv,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (log n)^3 *
    ((log n)^A)^2),mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (log n)^3 * (D:ℝ)^2)]

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.width_packet
