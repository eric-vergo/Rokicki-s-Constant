/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassLead
import research.external.PrimeClassProjection
import research.external.PrimeClassPacket
import research.external.PrimeClassCost
import research.PrimeClassVariance
import research.PrimeClassEnergy

/-! # Both word-count inputs for every balanced partition of the reduced classes -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag

variable {q : ℕ} [NeZero q]

private theorem extend (w : (ZMod q)ˣ → Fin 2) :
    ∃ v : ℕ → ℝ, Function.Periodic v q ∧ (∀ t, |v t| ≤ 1) ∧
      ∀ k, v (coprimePrime q k) = Binary.sign (digits w) k := by
  let g (a : ZMod q) : ℝ := if h : IsUnit a then (if w h.unit = 1 then -1 else 1) else 0
  refine ⟨fun t ↦ g t, fun t ↦ by simp, fun t ↦ ?_, fun k ↦ ?_⟩
  · change |g t| ≤ 1
    unfold g
    split_ifs <;> norm_num
  · have h := (coprimePrimeUnit q k).isUnit
    change g (coprimePrimeUnit q k).val = _
    rw [show g (coprimePrimeUnit q k).val = (if w h.unit = 1 then -1 else 1) by
      unfold g; rw [dif_pos h]]
    rw [show h.unit = coprimePrimeUnit q k from Units.ext h.unit_spec]
    rfl

private theorem width {P A H : ℕ} {L : ℝ} (hl : 80000 ≤ L) (hp : (P:ℝ) ≤ L^A)
    (hh : L^(2*A+4) ≤ 2*(H:ℝ)) : 40000*L^3*P^2 ≤ H := by
  have hl' : 0 < L := by linarith
  rw [pow_add,mul_comm 2 A,pow_mul] at hh
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2)
    (by positivity : 0 ≤ 40000*L^3)) ?_
  linarith only [hh,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L^3 * (L^A)^2)]

theorem costLaw_proof (q : ℕ) [NeZero q] : costLaw q := by
  intro A
  let K := 2*A+4
  filter_upwards [packetLaw_proof q K (by unfold K; omega),projectionLaw_proof q (2*K+2),
    height_upper q,log_top.eventually_ge_atTop 80000,eventually_gt_atTop 0]
    with n hp hproj hu hl hn P hP w f hf
  obtain ⟨H,R,S,hH,hN,h₁,h₂,hR,hb,hm,hs⟩ := hp
  obtain ⟨v,hv,hv₁,hv₂⟩ := extend w
  have hv₃ (k : ℕ) : |v (coprimePrime q k)| = 1 := by
    rw [hv₂,Binary.sign]
    split <;> norm_num
  have ht := varianceLaw_proof q R (coprimePrime q (2*n)) H (NeZero.pos q) S
    (fun ℓ hℓ ↦ by obtain ⟨h,hh,h',h''⟩ := hs ℓ hℓ; exact ⟨h,hh,by omega,h''⟩) v hv hv₁
  have hmix := hproj H S (fun ℓ hℓ ↦ by
    obtain ⟨h,hh,h',h''⟩ := hs ℓ hℓ
    exact ⟨h,hh,h',(Nat.cast_le.mpr h'').trans hR⟩) v hv hv₁ hv₃
  have hh := hN.trans ((height_lower q n).trans (Nat.sub_le _ 1))
  have hstrict := coprimePrime_strictMono (NeZero.ne q)
  have he := energyLaw_proof _ _ n H hstrict hh P f hf
  have hpair := pairingLaw_proof _ (digits w) n H hstrict hh (test v S H)
  simp_rw [hv₂] at hmix
  rw [← hpair] at hmix
  have hpos : 0 ≤ mass S := by unfold mass; positivity
  have hc := (pow_le_pow_left₀ (by positivity) hmix 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [mul_assoc 4 (q:ℝ)] at ht
  rw [mul_assoc 16 (q:ℝ)] at hb
  have hl' : 0 < log n := by linarith
  have hw := width hl hP h₂
  have hz := cost (by positivity) hl' (by positivity) hu hm hb hw
    (by positivity) he ht hc
  refine hz.trans ?_
  have hf₀ := sum_nonneg (s := Ico n (2*n)) (fun i _ ↦ (hf.1 i).1)
  apply mul_le_mul_of_nonneg_right _ hf₀
  rw [show 2*A+6 = 2+K by unfold K; omega,pow_add,← mul_assoc]
  gcongr

theorem budgetLaw_proof (q : ℕ) [NeZero q] (w : (ZMod q)ˣ → Fin 2) :
    Binary.budgetLaw (digits w) := by
  intro A _
  refine ⟨1/1200,(2*⌈A⌉₊+6:ℕ),by norm_num,by positivity,?_⟩
  filter_upwards [costLaw_proof q ⌈A⌉₊,log_top.eventually_ge_atTop 1]
    with n h hl P _ hp f hf
  have hP : (P:ℝ) ≤ (log n)^⌈A⌉₊ := by
    rw [← Real.rpow_natCast]
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A))
  rw [Real.rpow_natCast]
  linarith only [h P hP w f hf]

theorem inputLaw_proof (q : ℕ) [NeZero q] : inputLaw q :=
  fun w ↦ ⟨balanced_lead q w,budgetLaw_proof q w⟩

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.costLaw_proof
#print axioms RokickiConstant.PrimeClass.budgetLaw_proof
#print axioms RokickiConstant.PrimeClass.inputLaw_proof
