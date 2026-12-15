/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassPacketTargets
import research.external.PrimeClassRate
import research.PrimeLagScale

/-! # A packet of H² auxiliary primes selected by native rank -/

open Filter Finset Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag

private theorem log_bound (q K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 16 * (q:ℝ) * ((log n)^(2*K+2))^4 * (log n)^K ≤ n := by
  have ht := (log_power_small ((2*K+2)*4+K)).const_mul (16*(q:ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n he hn
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_add,pow_mul,← mul_assoc] at he
  exact he

private theorem lower_mass {R H n : ℕ} {S : Finset ℕ} (h : 0 < H) (hc : S.card = H^2)
    (hl : 4 ≤ log n) (hu : (R:ℝ) ≤ 4*H^2*log n)
    (hs : ∀ ℓ ∈ S, 0 < ℓ ∧ ℓ ≤ R) :
    1 ≤ 4 * log n * mass S := by
  have ht : 0 < log n := by linarith
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (H:ℝ)^2)).mp
  rw [mul_one,mass,← mul_assoc,mul_sum]
  have hh : (H:ℝ)^2 = ∑ _ℓ ∈ S, (1:ℝ) := by simp [hc]
  refine hh.trans_le <| sum_le_sum fun ℓ hℓ ↦ ?_
  obtain ⟨h₁,h₂⟩ := hs ℓ hℓ
  field_simp
  linarith only [(Nat.cast_le.mpr h₂).trans hu]

theorem packetLaw_proof (q : ℕ) [NeZero q] : packetLaw q := by
  intro K hK
  let width := fun n : ℕ ↦ ⌊(log n)^K⌋₊
  have ht : Tendsto width atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by omega : K ≠ 0)).comp log_top)
  have ht' : Tendsto (fun n ↦ width n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht
  filter_upwards [ht.eventually_ge_atTop (10+q),ht'.eventually (height_upper q),
    log_power_le (K*2),log_bound q K,log_top.eventually_ge_atTop 4]
    with n hH hu hn hb hl
  let H := width n
  let R := coprimePrime q (2*H^2)
  let S := (Ico (H^2) (2*H^2)).image (coprimePrime q)
  change 10+q ≤ H at hH
  have hH' : 0 < H := by omega
  have hl' : 0 < log n := by linarith
  have h₁ : (H:ℝ) ≤ (log n)^K := Nat.floor_le (by positivity)
  have h₂ : (log n)^K ≤ 2*(H:ℝ) := by
    have hᵢ : (1:ℝ) ≤ H := by exact_mod_cast hH'
    linarith only [hᵢ,show (log n)^K < (H:ℝ)+1 from Nat.lt_floor_add_one _]
  rw [pow_mul] at hn
  have hn' : H^2 ≤ n := by exact_mod_cast (pow_le_pow_left₀ (by positivity) h₁ 2).trans hn
  have hu' : (R:ℝ) ≤ 4*(H:ℝ)^2*log n := by
    refine hu.trans ?_
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (by exact_mod_cast hn')) (by positivity)
  have hr : (R:ℝ) ≤ (log n)^(2*K+2) := by
    refine hu'.trans ?_
    rw [pow_add,mul_comm 2 K,pow_mul]
    calc
      _ ≤ 4 * ((log n)^K)^2 * log n := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((log n)^K)^2 * log n)]
  have hs (ℓ : ℕ) (hm : ℓ ∈ S) : ℓ.Prime ∧ q < ℓ ∧ 8*H < ℓ ∧ ℓ ≤ R := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [mem_Ico] at hi
    have he := height_lower q i
    have hv : 8*H ≤ H^2 := by nlinarith
    exact ⟨prime_coprimePrime (NeZero.ne q) i,by omega,by omega,
      (coprimePrime_strictMono (NeZero.ne q)).monotone hi.2.le⟩
  have hc : S.card = H^2 := by
    simp only [S,card_image_of_injective _ (coprimePrime_strictMono (NeZero.ne q)).injective,
      Nat.card_Ico]
    omega
  refine ⟨H,R,S,hH',by nlinarith,h₁,h₂,hr,le_trans ?_ hb,
    lower_mass hH' hc hl hu' (fun ℓ hm ↦ ⟨(hs ℓ hm).1.pos,(hs ℓ hm).2.2.2⟩),hs⟩
  gcongr

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.packetLaw_proof
