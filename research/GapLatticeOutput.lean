/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticeCharge

/-! # The sharp upper rate and both actual sums on a single replacement -/

open Filter Real
namespace RokickiConstant.GapModel
namespace Box.Lattice.Schedule

variable {b c M N : ℕ} {A : Bases b c} (S : Schedule A M N) (d : S.scheme.Digits)

lemma limit {t : ℝ} (ht : log ((b*c:ℕ):ℝ) < t) :
    ∀ᶠ n : ℕ in atTop, edits (S.seq d) primes n * log (log n) ≤ t*n := by
  obtain ⟨a,ha,hat⟩ := exists_between ht
  have hr := rate A.big S.R.W.tiny (S.spacing d) ha
  let δ := (t-a)/5
  have hδ : 0 < δ := by unfold δ; linarith
  have hs := S.sparse hδ
  have hd : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2*n; omega) tendsto_id
  filter_upwards [hr,hs,hd.eventually hs,eventually_gt_atTop 1,width_le_shell,
    critical_budget 1 0 δ hδ,loglog_grows.eventually_gt_atTop 0,eventually_ge_atTop A.g.factorial]
      with n h₀ h₁ h₂ hn hw hg hl hc
  have hu : log (log n) ≤ δ*n := by
    simpa using hg.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) hδ.le)
  have h₃ : log (log n) ≤ log (log ((2*n:ℕ):ℝ)) :=
    log_le_log (log_pos (by exact_mod_cast hn)) (log_le_log (by positivity)
      (Nat.cast_le.mpr (by omega)))
  have hv := (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (S.charges (2*n)).card)).trans h₂
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (S.count d hc hw) :
    (edits (S.seq d) primes n:ℝ) ≤ _) hl.le
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  push_cast at h
  unfold δ at hu hv h₁
  linarith only [h,h₀,h₁,hv,hu]

lemma properties (S : Schedule A (4*M) (N+1)) (d : S.scheme.Digits) : output (b*c) M N (S.seq d) := by
  have hu (i) : S.seq d i ≡ primes i [MOD 4*M] := (S.congr d i).of_dvd (dvd_mul_right ..)
  have hf (i) : S.seq d i ≡ primes i [MOD 4] := (hu i).of_dvd (dvd_mul_right ..)
  have he (i) : S.seq d i ≤ primes i + 3*S.R.W.cap i := S.upper d i
  refine ⟨S.strict d,fun i hi ↦ S.early d ((Nat.lt_succ_of_le hi).trans_le
    (S.R.W.stage 0).plan.late),S.lower d,fun i ↦ (hu i).of_dvd (dvd_mul_left ..),
    hf,reading_eq hf,?_,?_,negligible_of_tiny S.R.W.tiny_three (fun i ↦ ⟨S.lower d i,he i⟩),
    fun _ hc ↦ S.limit d hc⟩
  · intro m hm
    filter_upwards [S.R.W.idx_grows.eventually_ge_atTop m] with i hi
    exact (S.congr d i).of_dvd (dvd_mul_of_dvd_right
      (Nat.dvd_factorial hm (hi.trans (Nat.le_succ _))) _)
  · intro ε hε
    filter_upwards [S.R.W.tiny_three ε hε,loglog_grows.eventually_ge_atTop 0] with i hi hl
    refine (mul_le_mul_of_nonneg_right ?_ hl).trans hi
    rw [sub_le_iff_le_add,add_comm _ (primes i:ℝ)]
    exact_mod_cast he i


lemma padded_sum {u : ℕ} (hu : 2 ≤ u) : Summable (entry u S.padded) := by
  have hp : Summable (entry u S.pad) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by unfold entry; positivity) ?_ (prime_sum hu)
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    rcases lt_or_ge i (S.R.W.cut 0) with h|h
    · simp [pad,h.not_ge]
    exact ((S.pad_le i).trans (S.allowance_le i)).trans
      ((S.R.W.active i).cap_le (S.R.W.above_cut h))
  convert (S.R.base_sum hu).add hp using 1
  funext i
  simp [entry,padded,add_div]

lemma realize {u : ℕ} (hu : 2 ≤ u) :
    HasSum (entry u (S.seq d)) ((∑' i, entry u S.padded i) + S.scheme.value u d) := by
  have he : HasSum (entry u (S.extra d)) (S.scheme.value u d) := by
    apply (S.last_mono.injective.hasSum_iff (fun i hi ↦ by simp [entry,S.extra_zero d hi])).mp
    have ht : entry u (S.extra d) ∘ S.last = S.scheme.pulse u d := by
      funext j
      rw [Function.comp_apply,entry,S.extra_at]
      rfl
    rw [ht]
    exact (S.scheme.summable_pulse hu d).hasSum
  convert (S.padded_sum hu).hasSum.add he using 1
  funext i
  simp [entry,seq,add_div]

end Box.Lattice.Schedule

end RokickiConstant.GapModel
