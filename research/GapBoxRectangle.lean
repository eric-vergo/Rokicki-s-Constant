/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBoxCoding
import research.GapBoxPlace
import research.GapLiftSlots

/-! # One prime replacement with prescribed full sums at two coprime bases -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Box

namespace Route
variable {B M N : ℕ} (R : Route B M N) (d : R.plan.Digits)

noncomputable def cost (i : ℕ) := R.W.cap i + 2*R.W.cap (aim B i)

private lemma ordinary {i : ℕ} (hi : R.seq d i ≠ primes i) (he : ¬exceptional B R.cost i) :
    ∃ j, R.last j = i ∧ R.last j = aim B (R.edge j) := by
  have hz : R.W.base i = primes i := by
    by_contra hn
    have hp : 0 < i := by
      by_contra! h
      exact hn ((R.W.active i).early _ (h.trans (Nat.zero_le _)))
    have hs := (R.W.active i).sparse (i-1) (by rw [Nat.sub_add_cancel hp]; exact hn)
    apply he
    exact Or.inl (hs.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hm : i ∈ Set.range R.last := by
    by_contra h
    exact hi (by rw [seq,hz,R.extra_zero d h,add_zero])
  obtain ⟨j,rfl⟩ := hm
  refine ⟨j,rfl,?_⟩
  by_cases h : 2*R.W.cap (aim B (R.edge j)) < step primes (aim B (R.edge j))
  · exact ite_eq_left h
  have hv : R.last j = R.edge j := ite_eq_right h
  rw [hv] at he
  exact (he (Or.inr ((not_lt.mp h).trans (Nat.le_add_left ..)))).elim

lemma spacing : spaced B R.cost (R.seq d) := by
  intro i j hi he hj he' hij
  obtain ⟨u,rfl,_⟩ := R.ordinary d hi he
  obtain ⟨v,rfl,hv⟩ := R.ordinary d hj he'
  have huv := R.rising.monotone (show u+1 ≤ v from R.last_mono.lt_iff_lt.mp hij)
  rw [R.ends] at huv
  have := width_mono B (show R.last u ≤ R.edge v by omega)
  unfold aim at hv
  omega

lemma properties (R : Route B (4*M) (N+1)) (d : R.plan.Digits) : output B M N (R.seq d) := by
  have hu (i) : R.seq d i ≡ primes i [MOD 4*M] := (R.congr d i).of_dvd (dvd_mul_right ..)
  have hf (i) : R.seq d i ≡ primes i [MOD 4] := (hu i).of_dvd (dvd_mul_right ..)
  have he (i) : R.seq d i ≤ primes i + 3*R.W.cap i := (R.upper d i).trans (by omega)
  refine ⟨R.strict d,fun i hi ↦ R.early d ((Nat.lt_succ_of_le hi).trans_le
    (R.W.stage 0).plan.late),R.lower d,fun i ↦ (hu i).of_dvd (dvd_mul_left ..),
    hf,reading_eq hf,?_,?_,negligible_of_tiny R.W.tiny_three (fun i ↦ ⟨R.lower d i,he i⟩),
    fun _ hc ↦ rate R.big (tiny_aim R.big R.W.tiny) (R.spacing d) hc⟩
  · intro m hm
    filter_upwards [R.W.idx_grows.eventually_ge_atTop m] with i hi
    exact (R.congr d i).of_dvd (dvd_mul_of_dvd_right
      (Nat.dvd_factorial hm (hi.trans (Nat.le_succ _))) _)
  · intro ε hε
    filter_upwards [R.W.tiny_three ε hε,loglog_grows.eventually_ge_atTop 0] with i hi hl
    refine (mul_le_mul_of_nonneg_right ?_ hl).trans hi
    rw [sub_le_iff_le_add,add_comm _ (primes i:ℝ)]
    exact_mod_cast he i

end Route

theorem rectangleLaw_proof : rectangleLaw := by
  intro b c M N hb hc h hm
  have hB : 2 < b*c := by nlinarith
  obtain ⟨W⟩ := wheel_exists ((b*c)*(4*M)) (N+1) (by positivity)
  let R : Route (b*c) (4*M) (N+1) := ⟨hB,by positivity,W⟩
  obtain ⟨l,r,s,t,hl,hs,hf⟩ := codingLaw_proof b c hb hc h R.plan
  let a := ∑' i, entry b R.W.base i
  let e := ∑' i, entry c R.W.base i
  refine ⟨a+l,a+r,e+s,e+t,by linarith,by linarith,?_⟩
  intro y hy z hz
  obtain ⟨d,hd,hd'⟩ := hf (y-a) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (z-e) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨_,R.properties d,?_,?_⟩
  · simpa only [hd,a,add_sub_cancel] using R.realize d hb
  · simpa only [hd',e,add_sub_cancel] using R.realize d hc

end Box

end RokickiConstant.GapModel
