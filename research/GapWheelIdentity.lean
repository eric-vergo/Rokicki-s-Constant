/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWheelTargets

/-! # Discounted gaps in the coprime walk -/

open Filter Topology
open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapWheelTargets

private theorem infinite_coprime_after {W : ℕ} (hW : 0 < W) (p : ℕ) :
    (Set.ofPred fun x : ℕ ↦ p < x ∧ x.Coprime W).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  refine ⟨1 + (a + p + 1) * W, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [Nat.le_mul_of_pos_right (a + p + 1) hW]
  · simp [Nat.coprime_add_mul_right_left]
  · nlinarith [Nat.le_mul_of_pos_right (a + p + 1) hW]

/-- Every listed wheel successor is greater than its start and survives the wheel. -/
theorem coprimeSuccessor_mem {W p : ℕ} (hW : 0 < W) (j : ℕ) :
    p < coprimeSuccessor W p j ∧ (coprimeSuccessor W p j).Coprime W :=
  Nat.nth_mem_of_infinite (infinite_coprime_after hW p) j

/-- Restarting at the first wheel successor drops that survivor from the enumeration. -/
theorem coprimeSuccessor_shift {W p : ℕ} (hW : 0 < W) (j : ℕ) :
    coprimeSuccessor W (coprimeSuccessor W p 0) j = coprimeSuccessor W p (j + 1) := by
  let q := coprimeSuccessor W p 0
  have hm : StrictMono (coprimeSuccessor W p) := Nat.nth_strictMono (infinite_coprime_after hW p)
  let f := fun i ↦ coprimeSuccessor W p (i + 1)
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := fun x : ℕ ↦ q < x ∧ x.Coprime W) f
  · intro x hx
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := fun x : ℕ ↦ p < x ∧ x.Coprime W)
      (show p < x ∧ x.Coprime W from ⟨lt_trans (coprimeSuccessor_mem hW 0).1 hx.1, hx.2⟩)
    change coprimeSuccessor W p i = x at hi
    cases i with
    | zero => exact (ne_of_lt hx.1 hi).elim
    | succ i => exact ⟨i, fun hf ↦ (infinite_coprime_after hW q hf).elim, hi⟩
  · intro i _
    exact ⟨hm (Nat.zero_lt_succ i), (coprimeSuccessor_mem hW (i + 1)).2⟩
  · exact (hm.comp (strictMono_nat_of_lt_succ fun i ↦ Nat.lt_succ_self (i + 1))).strictMonoOn _
  · exact fun hf ↦ (infinite_coprime_after hW q hf).elim

private noncomputable def step (W p j : ℕ) : ℕ :=
  coprimeSuccessor W p j - (if j = 0 then p else coprimeSuccessor W p (j - 1))

private theorem step_bounds {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) (j : ℕ) :
    0 < step W p j ∧ step W p j ≤ W := by
  have h := infinite_coprime_after hW p
  cases j with
  | zero =>
    simp only [step, ↓reduceIte]
    have hle : coprimeSuccessor W p 0 ≤ p + W :=
      (Nat.isLeast_nth_of_infinite h 0).2 ⟨⟨by omega, by simpa using hp⟩, by simp⟩
    have := (coprimeSuccessor_mem (p := p) hW 0).1
    omega
  | succ j =>
    simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have ha := coprimeSuccessor_mem (p := p) hW j
    have hlt : coprimeSuccessor W p j < coprimeSuccessor W p (j + 1) :=
      Nat.nth_strictMono h (Nat.lt_succ_self j)
    have hle : coprimeSuccessor W p (j + 1) ≤ coprimeSuccessor W p j + W :=
      (Nat.nth_add_one_le_iff h (q := coprimeSuccessor W p j + W)
        ⟨by omega, by simpa using ha.2⟩).2 (by change coprimeSuccessor W p j < _; omega)
    omega

private theorem wheel_hasSum {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    HasSum (fun j ↦ (step W p j : ℝ) / 2 ^ (j + 1)) (wheelValue W p) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) (summable_geometric_two' W)
  rw [pow_succ, div_div]
  grw [show (step W p j : ℝ) ≤ W by exact_mod_cast (step_bounds hW hp j).2]
  rw [mul_comm]

/-- Every discounted coprime walk from a surviving integer has value in (0,W]. -/
theorem wheelValue_bounds {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    0 < wheelValue W p ∧ wheelValue W p ≤ W := by
  have hs := wheel_hasSum hW hp
  constructor
  · have h := hs.summable.tsum_pos (fun i ↦ by positivity) 0 (by
      have hpos : 0 < (step W p 0 : ℝ) := by exact_mod_cast (step_bounds hW hp 0).1
      positivity)
    rwa [hs.tsum_eq] at h
  · rw [← hs.tsum_eq, ← tsum_geometric_two' (W : ℝ)]
    apply hs.summable.tsum_le_tsum _ (summable_geometric_two' W)
    intro j
    rw [pow_succ, div_div, mul_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (step_bounds hW hp j).2) (by positivity)

/-- Every successor gap is at least one, so its discounted average is also at least one. -/
theorem one_le_wheelValue {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    1 ≤ wheelValue W p := by
  have hs := wheel_hasSum hW hp
  rw [← hs.tsum_eq, ← tsum_geometric_two' (1 : ℝ)]
  apply (summable_geometric_two' 1).tsum_le_tsum _ hs.summable
  intro j
  rw [pow_succ, div_div, mul_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (step_bounds hW hp j).1) (by positivity)

/-- Doubling the walk value removes its first discounted gap. -/
theorem wheelValue_succ {W p : ℕ} (hW : 0 < W) (hp : p.Coprime W) :
    2 * wheelValue W p = (coprimeSuccessor W p 0 : ℝ) - p +
      wheelValue W (coprimeSuccessor W p 0) := by
  have ht := (hasSum_nat_add_iff' 1).mpr (wheel_hasSum hW hp)
  have ht' := (wheel_hasSum hW (coprimeSuccessor_mem (p := p) hW 0).2).div_const 2
  have he := ht.unique (by
    convert ht' using 1
    funext j
    have hstep : step W p (j + 1) = step W (coprimeSuccessor W p 0) j := by
      cases j <;> simp [step, coprimeSuccessor_shift hW]
    rw [hstep, pow_succ]
    ring)
  simp [step, Nat.cast_sub (coprimeSuccessor_mem (p := p) hW 0).1.le] at he
  linarith

/-- Across a finite interval with coprime endpoints, the surplus is the sum of the
walk values at all intervening coprime integers. -/
theorem wheelValue_interval {W p q : ℕ} (hW : 0 < W) (hp : p.Coprime W)
    (hq : q.Coprime W) (hpq : p < q) :
    (∑ x ∈ Finset.Ioo p q with x.Coprime W, wheelValue W x) =
      (q : ℝ) - p + wheelValue W q - 2 * wheelValue W p := by
  let r := coprimeSuccessor W p 0
  have hr := coprimeSuccessor_mem (p := p) hW 0
  have hmin (x : ℕ) (hx : p < x) (hc : x.Coprime W) : r ≤ x :=
    (Nat.isLeast_nth_of_infinite (infinite_coprime_after hW p) 0).2 ⟨⟨hx, hc⟩, by simp⟩
  have hpr : p < r := hr.1
  have hrec := wheelValue_succ hW hp
  change 2 * wheelValue W p = (r : ℝ) - p + wheelValue W r at hrec
  rcases (hmin q hpq hq).lt_or_eq with hrq | heq
  · have hsplit : (Finset.Ioo p q).filter (fun x ↦ x.Coprime W) =
        insert r ((Finset.Ioo r q).filter (fun x ↦ x.Coprime W)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hpx, hxq⟩, hc⟩
        rcases (hmin x hpx hc).lt_or_eq with hrx | he
        · exact Or.inr ⟨⟨hrx, hxq⟩, hc⟩
        · exact Or.inl he.symm
      · rintro (rfl | ⟨⟨hrx, hxq⟩, hc⟩)
        · exact ⟨⟨hpr, hrq⟩, hr.2⟩
        · exact ⟨⟨hpr.trans hrx, hxq⟩, hc⟩
    rw [hsplit, Finset.sum_insert (by simp), wheelValue_interval hW hr.2 hq hrq]
    linarith
  · have hempty : (Finset.Ioo p q).filter (fun x ↦ x.Coprime W) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hpx, hxq⟩ := Finset.mem_Ioo.mp hx
      exact (hmin x hpx hc).not_gt (heq ▸ hxq)
    rw [hempty, Finset.sum_empty]
    rw [heq] at hrec
    linarith
termination_by q - p

private theorem prime_coprime {W n : ℕ} (hb : beyondFactors W n) (j : ℕ) :
    (Nat.nth Nat.Prime (n + j)).Coprime W := by
  apply (Nat.prime_nth_prime _).coprime_iff_not_dvd.mpr
  intro hd
  exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.le_add_right n j)).not_gt (hb _ (Nat.prime_nth_prime _) hd)

/-- The general skipped-composite identity, including convergence of its series. -/
theorem skippedCompositeIdentity_proof : skippedCompositeIdentity := by
  intro W n hW hb
  let p := fun j ↦ Nat.nth Nat.Prime (n + j)
  let f := fun j ↦ wheelValue W (p j)
  have hf (j) : 0 < f j ∧ f j ≤ W := wheelValue_bounds hW (prime_coprime hb j)
  have hs : Summable (fun j ↦ f j / (2 : ℝ) ^ j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hf j).1.le (by positivity))
      (fun j ↦ ?_) ((summable_geometric_two).mul_left (W : ℝ))
    simpa [div_pow, div_eq_mul_inv] using
      (div_le_div_of_nonneg_right (hf j).2 (by positivity : 0 ≤ (2 : ℝ) ^ j))
  have ht := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one] at ht
  have hg := (hasSum_primeTail (n + 1)).sub (hasSum_primeTail n)
  have h := ((hg.add ht).sub hs.hasSum)
  convert h using 1
  · funext j
    have hi := wheelValue_interval hW (prime_coprime hb j) (prime_coprime hb (j + 1))
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega))
    change skippedWeight W (n + j) / _ = _
    unfold skippedWeight
    rw [show n + j + 1 = n + (j + 1) by omega, hi]
    dsimp [p, f]
    rw [show n + 1 + j = n + (j + 1) by omega, pow_succ]
    ring
  · dsimp [f, p]
    rw [gapTail_eq, primeTail_succ]
    ring

/-- A square congruent to one modulo the wheel lies inside some later prime gap. -/
private theorem exists_skipped {W : ℕ} (hW : 0 < W) (n : ℕ) :
    ∃ j x : ℕ, x ∈ Finset.Ioo (Nat.nth Nat.Prime (n + j))
      (Nat.nth Nat.Prime (n + j + 1)) ∧ x.Coprime W := by
  let p := Nat.nth Nat.Prime n
  let a := 1 + (p + 1) * W
  let x := a ^ 2
  have hpa : p < a := by dsimp [a]; have := Nat.le_mul_of_pos_right (p + 1) hW; omega
  have hpx : p < x := by dsimp [x]; nlinarith
  have hc : a.Coprime W := by simp [a, Nat.coprime_add_mul_right_left]
  let k := Nat.count Nat.Prime x
  have hnk : n < k := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 hpx
  have hupper : x < Nat.nth Nat.Prime k := by
    apply lt_of_le_of_ne (Nat.le_nth_count Nat.infinite_setOfPred_prime x)
    intro he
    exact (Nat.Prime.not_prime_pow (x := a) (n := 2) (by decide))
      (he ▸ Nat.prime_nth_prime k : x.Prime)
  refine ⟨k - n - 1, x, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hc.pow_left 2⟩
  · exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 (by change _ < k; omega)
  · rwa [show n + (k - n - 1) + 1 = k by omega]

/-- Positive skipped weight occurs at arbitrarily late prime indices for every positive modulus. -/
theorem exists_pos_skippedWeight {W : ℕ} (hW : 0 < W) (n : ℕ) :
    ∃ j, 0 < skippedWeight W (n + j) := by
  obtain ⟨j, x, hx, hc⟩ := exists_skipped hW n
  refine ⟨j, (wheelValue_bounds hW hc).1.trans_le ?_⟩
  unfold skippedWeight
  apply Finset.single_le_sum (f := wheelValue W)
  · intro y hy
    exact (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le
  · exact Finset.mem_filter.mpr ⟨hx, hc⟩

/-- The coprime walk gives a strict lower bound for the actual discounted prime gaps. -/
theorem strictLowerBound_proof : strictLowerBound := by
  intro W n hW hb
  have hs := skippedCompositeIdentity_proof W n hW hb
  have hnonneg (i : ℕ) : 0 ≤ skippedWeight W i := by
    apply Finset.sum_nonneg
    intro x hx
    exact (wheelValue_bounds hW (Finset.mem_filter.mp hx).2).1.le
  obtain ⟨j, hpos⟩ := exists_pos_skippedWeight hW n
  have h := hs.summable.tsum_pos (fun i ↦ div_nonneg (hnonneg _) (by positivity)) j
    (div_pos hpos (by positivity))
  rw [hs.tsum_eq] at h
  linarith

/-- When the next `L` steps agree, their contribution cancels exactly from the surplus. -/
theorem surplus_eq_of_agree {W n L : ℕ} (hW : 0 < W) (hb : beyondFactors W n)
    (ha : ∀ j < L, coprimeSuccessor W (Nat.nth Nat.Prime (n + j)) 0 =
      Nat.nth Nat.Prime (n + j + 1)) :
    gapTail n - wheelValue W (Nat.nth Nat.Prime n) =
      (gapTail (n + L) - wheelValue W (Nat.nth Nat.Prime (n + L))) / 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hw := wheelValue_succ hW (prime_coprime hb L)
    rw [ha L (Nat.lt_succ_self L)] at hw
    rw [ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)), Nat.add_succ, pow_succ,
      gapTail_succ (n + L)]
    field_simp
    linarith

/-- A finite shared prefix gives a strict two-sided enclosure using just the later gap tail. -/
theorem surplus_bounds_of_agree {W n L : ℕ} (hW : 0 < W) (hb : beyondFactors W n)
    (ha : ∀ j < L, coprimeSuccessor W (Nat.nth Nat.Prime (n + j)) 0 =
      Nat.nth Nat.Prime (n + j + 1)) :
    0 < gapTail n - wheelValue W (Nat.nth Nat.Prime n) ∧
      gapTail n - wheelValue W (Nat.nth Nat.Prime n) < gapTail (n + L) / 2 ^ L := by
  refine ⟨sub_pos.mpr (strictLowerBound_proof W n hW hb), ?_⟩
  rw [surplus_eq_of_agree hW hb ha]
  exact div_lt_div_of_pos_right (sub_lt_self _ (wheelValue_bounds hW (prime_coprime hb L)).1)
    (by positivity)

/-- Shifting a starting point by the modulus translates every wheel successor. -/
theorem coprimeSuccessor_add_period {W p : ℕ} (hW : 0 < W) (j : ℕ) :
    coprimeSuccessor W (p + W) j = coprimeSuccessor W p j + W := by
  have h := Nat.nth_add (p := fun x : ℕ ↦ p + W < x ∧ x.Coprime W) (m := W) (n := j)
    (fun k hk hk' ↦ by omega) (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (coprimeSuccessor_mem
      (p := p + W) hW j).1))
  simpa [coprimeSuccessor] using h.symm

/-- A full spatial period leaves the discounted wheel value unchanged. -/
theorem wheelValue_add_period {W p : ℕ} (hW : 0 < W) :
    wheelValue W (p + W) = wheelValue W p := by
  unfold wheelValue
  apply tsum_congr
  intro j
  cases j <;> simp [coprimeSuccessor_add_period hW] <;> omega

/-- Removing more integers by passing to a multiple of the wheel modulus can
only increase the discounted wheel value at a shared surviving start. -/
theorem wheelValue_le_of_dvd {W V p : ℕ} (hW : 0 < W) (hV : 0 < V) (hd : W ∣ V)
    (hp : p.Coprime V) : wheelValue W p ≤ wheelValue V p := by
  have hb (m : ℕ) (a : ℕ) (ha : a.Coprime V) :
      2 ^ m * (wheelValue W a - wheelValue V a) ≤ W := by
    induction m generalizing a with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [(wheelValue_bounds hW (ha.coprime_dvd_right hd)).2, (wheelValue_bounds hV ha).1]
    | succ m ih =>
      let b := coprimeSuccessor V a 0
      have hnext : a < b ∧ b.Coprime V := coprimeSuccessor_mem hV 0
      have hf := wheelValue_interval hW (ha.coprime_dvd_right hd)
        (hnext.2.coprime_dvd_right hd) hnext.1
      have hg := wheelValue_succ hV ha
      change 2 * wheelValue V a = (b : ℝ) - a + wheelValue V b at hg
      have hz : 0 ≤ ∑ y ∈ Finset.Ioo a b with y.Coprime W, wheelValue W y :=
        Finset.sum_nonneg fun y hy ↦ (wheelValue_bounds hW (Finset.mem_filter.mp hy).2).1.le
      rw [hf] at hz
      have he : 2 * (wheelValue W a - wheelValue V a) ≤ wheelValue W b - wheelValue V b := by linarith
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (ih b hnext.2)
  by_contra! h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((W : ℝ) / (wheelValue W p - wheelValue V p))
    (by norm_num : (1 : ℝ) < 2)
  exact (not_lt_of_ge (hb m p hp)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hm)

end RokickiConstant.GapWheelTargets

#print axioms RokickiConstant.GapWheelTargets.skippedCompositeIdentity_proof
#print axioms RokickiConstant.GapWheelTargets.strictLowerBound_proof

#print axioms RokickiConstant.GapWheelTargets.surplus_bounds_of_agree
