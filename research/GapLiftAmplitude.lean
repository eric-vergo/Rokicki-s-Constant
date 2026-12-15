/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftPairSwitchTargets

/-! # The exact response to moving an amount to the next index -/

namespace RokickiConstant.GapModel

lemma sent_le (a : ℕ → ℕ) (s : ℕ → Bool) (n : ℕ) : sent a s n ≤ a n := by
  unfold sent; split <;> simp

namespace Switch

noncomputable def entry (b : ℝ) (z : ℕ → ℕ) (n : ℕ) := (z n : ℝ) / b^(n+1)

variable {z a : ℕ → ℕ} {b : ℝ}

lemma base_summable (hz : Summable (term z)) (hb : 2 ≤ b) : Summable (entry b z) := by
  have hp : 0 < b := by linarith
  exact Summable.of_nonneg_of_le (fun _ ↦ by unfold entry; positivity)
    (fun _ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hb _)) hz

lemma sent_summable (ha : Summable (term a)) (hb : 2 ≤ b) (s : ℕ → Bool) :
    Summable (entry b (sent a s)) := by
  have hp : 0 < b := by linarith
  exact Summable.of_nonneg_of_le (fun _ ↦ by unfold entry; positivity)
    (fun i ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (sent_le a s i)) (by positivity))
    (base_summable ha hb)

lemma moved_sum (hz : Summable (term z)) (ha : Summable (term a)) (hb : 2 ≤ b)
    (s : ℕ → Bool) : HasSum (entry b (switched z a s))
      ((∑' n, entry b z n) + (∑' n, entry b a n) +
        (2/b-1) * ∑' n, entry b (sent a s) n) := by
  have hd := (sent_summable ha hb s).hasSum
  have hp : 0 < b := by linarith
  have hprev : HasSum (entry b (prev (sent a s))) ((1/b)*∑' n, entry b (sent a s) n) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : entry b (prev (sent a s)) 0 = 0 := by simp [entry,prev]
    rw [Finset.sum_range_one,h0,sub_zero]
    convert hd.mul_left (1/b) using 1
    funext n
    simp only [entry,prev,pow_succ]
    field_simp
  convert (((base_summable hz hb).hasSum.add (base_summable ha hb).hasSum).sub hd).add
    (hprev.mul_left 2) using 1
  · funext n
    simp only [entry,switched,Nat.cast_add,Nat.cast_sub (sent_le a s n),Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  · ring

lemma continuous_sent (ha : Summable (term a)) (hb : 2 ≤ b) :
    Continuous (fun s ↦ ∑' n, entry b (sent a s) n) := by
  have hp : 0 < b := by linarith
  refine continuous_tsum (f := fun n s ↦ entry b (sent a s) n) ?_ (base_summable ha hb) ?_
  · intro i
    let f : Bool → ℝ := fun t ↦ ((if t then a i else 0 : ℕ) : ℝ) / b^(i+1)
    exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply i)
  · intro n s
    rw [Real.norm_of_nonneg (by unfold entry; positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sent_le a s n)) (by positivity)

def toggle (s : ℕ → Bool) (n : ℕ) := Function.update s n (!s n)

def delta (a : ℕ → ℕ) (s : ℕ → Bool) (n : ℕ) : ℤ :=
  if s n then -(a n:ℤ) else a n

lemma moved_diff (hz : Summable (term z)) (ha : Summable (term a))
    (s : ℕ → Bool) (n j : ℕ) :
    higherSum (switched z a (toggle s n)) j - higherSum (switched z a s) j =
      (2/(j+3:ℝ)-1) * ((delta a s n:ℝ) / (j+3:ℝ)^(n+1)) := by
  let c : ℝ := j+3
  have hc : 2 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := (sent_summable ha hc (toggle s n)).hasSum.sub (sent_summable ha hc s).hasSum
  have he : (∑' i, entry c (sent a (toggle s n)) i) - (∑' i, entry c (sent a s) i) =
      (delta a s n:ℝ) / c^(n+1) := by
    apply h.unique
    convert hasSum_ite_eq n ((delta a s n:ℝ) / c^(n+1)) using 1
    funext i
    by_cases hi : i = n
    · subst i
      cases hs : s n <;> simp [toggle,entry,sent,delta,hs,neg_div]
    · simp [toggle,entry,sent,hi]
  change (∑' i, entry c (switched z a (toggle s n)) i) -
    (∑' i, entry c (switched z a s) i) = (2/c-1)*((delta a s n:ℝ) / c^(n+1))
  rw [(moved_sum hz ha hc _).tsum_eq,(moved_sum hz ha hc _).tsum_eq,← he]
  ring

end Switch

end RokickiConstant.GapModel
