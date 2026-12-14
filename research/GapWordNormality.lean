/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Decoding
import Mathlib.Algebra.Order.Chebyshev

/-! # Word frequencies of binary streams and their adjacent differences -/

open Real Filter Topology Finset
namespace RokickiConstant.GapWords

variable {K L : ℕ}

abbrev Bit := ZMod 2
abbrev Word (L : ℕ) := Fin L → Bit

/-- Binary differences are one precisely where adjacent digits change. -/
def delta (d : ℕ → Bit) (n : ℕ) : Bit := d (n + 1) - d n

/-- The overlapping length-L word beginning at start m. -/
def block (d : ℕ → Bit) (L m : ℕ) : Word L := fun i ↦ d (m + i)

/-- Difference of a finite word, omitting its initial bit. -/
def diff (w : Word (L + 1)) : Word L := fun i ↦ w i.succ - w i.castSucc

@[simp] theorem diff_block (d : ℕ → Bit) (L m : ℕ) : diff (block d (L + 1) m) = block (delta d) L m := by
  funext i
  simp [block, delta, diff, Nat.add_assoc]

/-- An initial bit and the word of successive differences specify a unique word. -/
def lifts (L : ℕ) : Word (L + 1) ≃ Bit × Word L where
  toFun w := (w 0, diff w)
  invFun v := fun i ↦ v.1 + ∑ j : Fin L with j.val < i.val, v.2 j
  left_inv w := by
    funext i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi : (univ.filter fun j : Fin L ↦ j.val < i.succ.val) =
          insert i (univ.filter fun j : Fin L ↦ j.val < i.castSucc.val) := by
        ext j
        simp [Fin.ext_iff]
        omega
      change w 0 + (∑ j : Fin L with j.val < i.succ.val, diff w j) = _
      rw [hi, sum_insert (by simp)]
      change _ + ((w i.succ - w i.castSucc) + _) = _
      change w 0 + _ = w i.castSucc at ih
      linear_combination ih
  right_inv v := by
    apply Prod.ext
    · simp
    · funext i
      have hi : (univ.filter fun j : Fin L ↦ j.val < i.succ.val) =
          insert i (univ.filter fun j : Fin L ↦ j.val < i.castSucc.val) := by
        ext j
        simp [Fin.ext_iff]
        omega
      change (_ + ∑ j : Fin L with j.val < i.succ.val, v.2 j) - (_ + _) = v.2 i
      rw [hi, sum_insert (by simp)]
      abel

/-- Number of occurrences in the first N starts, including blocks extending past N. -/
def count (d : ℕ → Bit) {L : ℕ} (w : Word L) (N : ℕ) : ℕ :=
  ((range N).filter fun m ↦ block d L m = w).card

/-- The exact prefix count of a gap word is the sum of its two lift counts. -/
theorem count_delta (d : ℕ → Bit) (w : Word L) (N : ℕ) :
    count (delta d) w N = ∑ a : Bit, count d ((lifts L).symm (a, w)) N := by
  classical
  simp only [count, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases h : block (delta d) L m = w
  · simp only [h, ↓reduceIte]
    have hi (a : Bit) : block d (L + 1) m = (lifts L).symm (a, w) ↔ a = d m := by
      rw [← Equiv.apply_eq_iff_eq (lifts L), Equiv.apply_symm_apply]
      change (block d (L + 1) m 0, diff _) = (a, w) ↔ _
      rw [diff_block, h]
      simp [block, eq_comm]
    simp [hi]
  · simp only [h, ↓reduceIte]
    apply Eq.symm
    apply sum_eq_zero
    intro a _
    apply ite_eq_right_iff.mpr
    intro he
    exact (h (by rw [← diff_block, he]; exact congrArg Prod.snd ((lifts L).apply_symm_apply (a,w)))).elim

/-- Normality using words whose binary alphabet is built into the type. -/
def Normal (d : ℕ → Bit) : Prop :=
  ∀ L (w : Word L), Tendsto (fun N : ℕ ↦ (count d w N : ℝ) / N) atTop (𝓝 (1 / 2 ^ L))

theorem Normal.delta {d : ℕ → Bit} (h : Normal d) : Normal (delta d) := by
  intro L w
  have hc := tendsto_finsetSum univ (fun a _ ↦ h _ ((lifts L).symm (a, w)))
  simp only [count_delta, Nat.cast_sum, sum_div]
  convert hc using 2
  simp [ZMod.card, pow_succ]

/-- Each lift count is bounded by the count of its difference word at exactly the same starts. -/
theorem count_le_delta (d : ℕ → Bit) (w : Word (L + 1)) (N : ℕ) :
    count d w N ≤ count (delta d) (diff w) N := by
  apply card_le_card
  intro m hm
  obtain ⟨hm, he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm, (diff_block d L m).symm.trans (congrArg diff he)⟩

/-- For any fixed positive length, normal differences give an eventual simultaneous
upper bound of three times the uniform frequency for every lift. -/
private theorem eventual_domination {d : ℕ → Bit} (h : Normal (delta d)) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ w : Word K, (count d w N : ℝ) / N ≤ 3 / 2 ^ K := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Filter.eventually_all]
  intro w
  have hlt : (1 : ℝ) / 2 ^ L < 3 / 2 ^ (L + 1) := by
    rw [pow_succ]
    field_simp
    norm_num
  filter_upwards [(tendsto_order.mp (h L (diff w))).2 _ hlt] with N hN
  exact (div_le_div_of_nonneg_right (by exact_mod_cast count_le_delta d w N)
    (Nat.cast_nonneg N)).trans hN.le

/-- Sum a block statistic by grouping the observed starting positions according to the word. -/
theorem sum_by_word (d : ℕ → Bit) (F : Word K → ℝ) (N : ℕ) :
    ∑ m ∈ range N, F (block d K m) = ∑ w, (count d w N : ℝ) * F w := by
  classical
  simp only [count, card_filter, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp [ite_mul]

private noncomputable def centered {α : Type*} [Fintype α] [DecidableEq α] (a x : α) : ℝ :=
  (if x = a then 1 else 0) - 1 / Fintype.card α

private theorem centered_sum {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ∑ x, centered a x = 0 := by
  have : Nonempty α := ⟨a⟩
  simp [centered, sum_sub_distrib, Fintype.card_ne_zero]

/-- Under uniform counting the sum of M independent centered block indicators has
second moment at most M. The estimate is stated before dividing by the number of samples. -/
private theorem centered_moments {α : Type*} [Fintype α] [DecidableEq α] (a : α) (M : ℕ) :
    (∑ v : Fin M → α, ∑ i, centered a (v i)) = 0 ∧
    (∑ v : Fin M → α, (∑ i, centered a (v i)) ^ 2) ≤
      (Fintype.card (Fin M → α) : ℝ) * M := by
  classical
  let : Nonempty α := ⟨a⟩
  induction M with
  | zero => simp
  | succ M ih =>
    let e := Fin.consEquiv (fun _ : Fin (M + 1) ↦ α)
    have he (x : α) (v : Fin M → α) :
        (∑ i, centered a (e (x,v) i)) = centered a x + ∑ i, centered a (v i) := by
      rw [Fin.sum_univ_succ]
      simp [e]
    have hcard : (Fintype.card α : ℝ) ≥ 1 := by exact_mod_cast Fintype.card_pos
    have hsq : (∑ x, centered a x ^ 2) ≤ Fintype.card α := by
      calc
        _ ≤ ∑ _ : α, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have ht : (1 : ℝ) / Fintype.card α ≤ 1 := by rwa [div_le_one (by positivity)]
          have hz : (0 : ℝ) ≤ 1 / Fintype.card α := by positivity
          unfold centered
          split <;> nlinarith [mul_nonneg hz (sub_nonneg.mpr ht)]
        _ = _ := by simp
    constructor
    · rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [he, sum_add_distrib, ih.1, add_zero, sum_const, nsmul_eq_mul, ← mul_sum, centered_sum, mul_zero]
    · rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [he, add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ih.1, mul_zero, add_zero]
      simp only [card_univ]
      rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Nat.cast_add_one]
      nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (Fintype.card (Fin M → α))),
        mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (Fintype.card α))]

private def chunks (M L : ℕ) : Word (M * L) ≃ (Fin M → Word L) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bit)).trans (Equiv.curry _ _ _)

private theorem chunks_block (d : ℕ → Bit) (m M L : ℕ) (i : Fin M) :
    chunks M L (block d (M * L) m) i = block d L (m + L * i) := by
  funext j
  change d (m + (j.val + L * i.val)) = d (m + L * i.val + j.val)
  congr 1
  omega

private theorem sum_centered_eq (d : ℕ → Bit) (a : Word L) (N : ℕ) :
    ∑ m ∈ range N, centered a (block d L m) = count d a N - N * (1 / 2 ^ L : ℝ) := by
  classical
  simp [centered, count, sum_sub_distrib, ZMod.card]

private theorem shift_error (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1) (N t : ℕ) :
    |(∑ m ∈ range N, f (m + t)) - ∑ m ∈ range N, f m| ≤ 2 * t := by
  have h (i : ℕ) : |∑ m ∈ range t, f (m + i)| ≤ t :=
    (abs_sum_le_sum_abs _ _).trans (by
      simpa using sum_le_sum (fun j (_ : j ∈ range t) ↦ hf (j + i)))
  have he : (∑ m ∈ range N, f (m + t)) - ∑ m ∈ range N, f m =
      (∑ j ∈ range t, f (j + N)) - ∑ j ∈ range t, f j := by
    have hx : ∑ m ∈ range (N + t), f m = ∑ m ∈ range (t + N), f m := by rw [Nat.add_comm N t]
    rw [sum_range_add, sum_range_add] at hx
    simpa only [Nat.add_comm] using (by linarith : (∑ m ∈ range N, f (t + m)) - ∑ m ∈ range N, f m =
      (∑ j ∈ range t, f (N + j)) - ∑ j ∈ range t, f j)
  rw [he]
  have h₀ := h 0
  simp only [Nat.add_zero] at h₀
  linarith [abs_sub (∑ j ∈ range t, f (j + N)) (∑ j ∈ range t, f j), h N]

/-- Collision probability for two starts sampled with replacement, divided by
the uniform collision probability at the same word length. -/
noncomputable def collisionRatio (d : ℕ → Bit) (L N : ℕ) : ℝ :=
  (2 : ℝ) ^ L * ∑ w : Word L, ((count d w N : ℝ) / N) ^ 2

/-- The same bound applies to all lengths. The cutoff may depend on length. -/
def boundedCollision (d : ℕ → Bit) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 0 < K → ∀ᶠ N : ℕ in atTop, collisionRatio d K N ≤ C

/-- Test a multiple separately at each word length and tolerance. -/
def sublinearCollision (d : ℕ → Bit) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧
    ∀ᶠ N : ℕ in atTop, collisionRatio d (M * L) N ≤ ε * M

/-- Arbitrarily small positive exponential rates suffice, with one block
multiple allowed for each length and rate. -/
def subexponentialCollision (d : ℕ → Bit) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ c : ℝ, 0 < c → ∃ M : ℕ, 0 < M ∧
    ∀ᶠ N : ℕ in atTop, collisionRatio d (M * L) N ≤ exp (c * M)

/-- A fixed bias forces exponential collision growth up to the finite boundary scale. -/
def collisionGrowthLaw (d : ℕ → Bit) : Prop :=
  ∀ (L : ℕ) (a : Word L) (N M : ℕ) (δ : ℝ), 0 < N → 0 < δ → δ ≤ 1 →
    4 * L * M ≤ δ * N → δ ≤ |(count d a N : ℝ) / N - 1 / 2 ^ L| →
    exp (δ ^ 2 / 16 * M) ≤ collisionRatio d (M * L) N

/-- Sum of centered occurrence indicators over M disjoint length-L chunks. -/
noncomputable def chunkScore (a : Word L) (M : ℕ) (v : Word (M * L)) : ℝ :=
  ∑ i : Fin M, centered a (chunks M L v i)

private theorem abs_centered_le (a w : Word L) : |centered a w| ≤ 1 := by
  have hcard : (1 : ℝ) ≤ Fintype.card (Word L) := by exact_mod_cast Fintype.card_pos
  have h₁ : (1 : ℝ) / Fintype.card (Word L) ≤ 1 := by rwa [div_le_one (by positivity)]
  have h₀ : (0 : ℝ) ≤ 1 / Fintype.card (Word L) := by positivity
  unfold centered
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Each of the M centered indicators has absolute value at most one. -/
theorem abs_chunkScore_le (a : Word L) (M : ℕ) (v : Word (M * L)) :
    |chunkScore a M v| ≤ M := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := univ) fun (i : Fin M) _ ↦ abs_centered_le a (chunks M L v i)

private theorem chunkScore_shift (d : ℕ → Bit) (a : Word L) (N M : ℕ) :
    |(∑ m ∈ range N, chunkScore a M (block d (M * L) m)) -
      M * (∑ m ∈ range N, centered a (block d L m))| ≤ M * (2 * L * M : ℝ) := by
  let f := fun m ↦ centered a (block d L m)
  let F := chunkScore a M
  let B := ∑ m ∈ range N, F (block d (M * L) m)
  let A := ∑ m ∈ range N, f m
  have hf (m) : |f m| ≤ 1 := abs_centered_le _ _
  have hBA : |B - M * A| ≤ M * (2 * L * M : ℝ) := by
    dsimp [B, F, chunkScore]
    simp_rw [chunks_block]
    change |(∑ m ∈ range N, ∑ i : Fin M, f (m + L * i)) - M * A| ≤ _
    rw [sum_comm, ← nsmul_eq_mul, ← Fin.sum_const, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin M, (2 * L * M : ℝ) := by
        apply sum_le_sum
        intro i _
        have hs := shift_error f hf N (L * i)
        push_cast at hs
        rw [← mul_assoc] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (by positivity))
      _ = _ := by simp
  exact hBA

/-- The score aggregated over overlapping starts differs from M times the centered
word count by at most a boundary term. -/
theorem chunkScore_bound (d : ℕ → Bit) (a : Word L) (N M : ℕ) :
    |(∑ m ∈ range N, chunkScore a M (block d (M * L) m)) -
      M * ((count d a N : ℝ) - N * (1 / 2 ^ L))| ≤ M * (2 * L * M : ℝ) := by
  rw [← sum_centered_eq]
  exact chunkScore_shift d a N M

/-- Under uniform counting the exponential moment factors over disjoint chunks. -/
theorem chunkScore_exp (a : Word L) (M : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ v, exp (t * chunkScore a M v)) ≤ (2 : ℝ) ^ (M * L) * exp (t ^ 2 * M) := by
  have h : (∑ w : Word L, exp (t * centered a w)) ≤ (2 : ℝ) ^ L * exp (t ^ 2) := by
    calc
      _ ≤ ∑ w : Word L, (exp (t ^ 2) + t * centered a w) := by
        apply sum_le_sum
        intro w _
        have hc := abs_centered_le a w
        have hx : |t * centered a w| ≤ |t| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
        have hs := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans ht))).2
        have hsq := sq_le_sq.mpr hx
        linarith [add_one_le_exp (t ^ 2)]
      _ = _ := by simp [sum_add_distrib, ← mul_sum, centered_sum, ZMod.card]
  have hh := pow_le_pow_left₀ (by positivity) h M
  rw [Fintype.sum_pow, ← (chunks M L).sum_comp, mul_pow, ← pow_mul,
    Nat.mul_comm L M, ← exp_nat_mul, mul_comm (M : ℝ)] at hh
  simpa only [chunkScore, mul_sum, Real.exp_sum] using hh

/-- A finite second-moment transfer. If every length-ML word has empirical frequency at
most C times uniform, then each length-L word is within sqrt(C/M) plus a boundary term
of its uniform frequency. Counts use the same first N starting positions. -/
theorem finite_transfer (d : ℕ → Bit) (a : Word L) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ v : Word (M * L), (count d v N : ℝ) / N ≤ C / 2 ^ (M * L)) :
    |(count d a N : ℝ) / N - 1 / 2 ^ L| ≤ Real.sqrt (C / M) + 2 * L * M / N := by
  classical
  let f := fun m ↦ centered a (block d L m)
  let F := fun v : Word (M * L) ↦ ∑ i : Fin M, centered a (chunks M L v i)
  let B := ∑ m ∈ range N, F (block d (M * L) m)
  let A := ∑ m ∈ range N, f m
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : (∑ v, F v ^ 2) ≤ (2 : ℝ) ^ (M * L) * M := by
    have h := (centered_moments a M).2
    rw [← (chunks M L).sum_comp] at h
    simpa [F, ZMod.card, ← pow_mul, Nat.mul_comm L M] using h
  have hmoment : (∑ m ∈ range N, (F (block d (M * L) m)) ^ 2) ≤ C * N * M := by
    rw [sum_by_word d (fun v ↦ F v ^ 2)]
    calc
      _ ≤ ∑ v, (C / 2 ^ (M * L) * N) * F v ^ 2 := by
        apply sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp (hdom v)) (sq_nonneg _)
      _ = (C / 2 ^ (M * L) * N) * ∑ v, F v ^ 2 := (mul_sum ..).symm
      _ ≤ (C / 2 ^ (M * L) * N) * (2 ^ (M * L) * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp
  have hsq : B ^ 2 ≤ (N : ℝ) * (C * N * M) :=
    (sq_sum_le_card_mul_sum_sq (s := range N) (f := fun m ↦ F (block d (M * L) m))).trans
      (by simpa using mul_le_mul_of_nonneg_left hmoment hn.le)
  have hroot := Real.sq_sqrt (div_nonneg hC hm.le)
  have hB : |B| ≤ N * M * Real.sqrt (C / M) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, hroot]
    apply hsq.trans_eq
    field_simp [hm.ne']
  have hBA : |B - M * A| ≤ M * (2 * L * M : ℝ) := chunkScore_shift d a N M
  have hA : |M * A| ≤ N * M * Real.sqrt (C / M) + M * (2 * L * M) := by
    have ht := abs_sub (B : ℝ) (B - M * A)
    rw [sub_sub_cancel] at ht
    linarith
  rw [abs_mul, abs_of_pos hm] at hA
  have he : (count d a N : ℝ) / N - 1 / 2 ^ L = A / N := by
    dsimp [A, f]
    rw [sum_centered_eq]
    field_simp
  rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  field_simp at *
  nlinarith

/-- A finite check on gap words alone controls each residue-word frequency. When the
length-(ML−1) gap words occur uniformly the hypothesis holds with C = 2. -/
theorem finite_transfer_of_gap_counts (d : ℕ → Bit) (a : Word L) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ v : Word (M * L - 1), (count (delta d) v N : ℝ) / N ≤ C / 2 ^ (M * L)) :
    |(count d a N : ℝ) / N - 1 / 2 ^ L| ≤ Real.sqrt (C / M) + 2 * L * M / N := by
  apply finite_transfer d a hN hM hC
  have hdom (K : ℕ) (hk : 0 < K)
      (h : ∀ v : Word (K - 1), (count (delta d) v N : ℝ) / N ≤ C / 2 ^ K) :
      ∀ v : Word K, (count d v N : ℝ) / N ≤ C / 2 ^ K := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro w
    exact (div_le_div_of_nonneg_right (by exact_mod_cast count_le_delta d w N)
      (Nat.cast_nonneg N)).trans (h (diff w))
  exact hdom _ (Nat.mul_pos hM hL) hg

/-- A fixed positive multiple of the uniform cylinder frequencies as eventual upper bounds
at every word length suffices for binary normality. -/
theorem normal_of_eventual_domination {d : ℕ → Bit} {C : ℝ} (hC : 0 < C)
    (h : ∀ K : ℕ, 0 < K → ∀ᶠ N : ℕ in atTop, ∀ w : Word K,
      (count d w N : ℝ) / N ≤ C / 2^K) : Normal d := by
  intro L a
  by_cases hL : L = 0
  · subst L
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [count, Subsingleton.elim (block d 0 _) a, hn]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((4*C) / ε ^ 2)
  have hm : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hmn : 0 < M := by exact_mod_cast hm
  have hroot : Real.sqrt (C / M) < ε / 2 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    rw [div_lt_iff₀ hm]
    have := (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hM
    nlinarith
  have hd := h _ (Nat.mul_pos hmn (Nat.pos_of_ne_zero hL))
  have hb := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (2 * L * M : ℝ))).2
    (ε / 2) (by positivity)
  filter_upwards [hd, hb, eventually_ge_atTop 1] with N hdom hbN hN
  rw [Real.dist_eq]
  exact (finite_transfer d a hN hmn hC.le hdom).trans_lt (by linarith)

/-- Normality of the gap stream forces normality of each individual lift. -/
theorem normal_of_delta {d : ℕ → Bit} (h : Normal (delta d)) : Normal d :=
  normal_of_eventual_domination (by norm_num : (0 : ℝ) < 3) fun _ hk ↦ eventual_domination h hk

/-- Binary normality is invariant under taking adjacent differences. -/
theorem normal_delta_iff (d : ℕ → Bit) : Normal (delta d) ↔ Normal d :=
  ⟨normal_of_delta, Normal.delta⟩

/-- The typed finite alphabet and the project's ordinary digit-sequence definition agree. -/
theorem normal_iff_isNormalSeq (d : ℕ → Bit) :
    Normal d ↔ IsNormalSeq 2 (fun n ↦ (d n).val) := by
  have hc (L : ℕ) (w : Word L) (N : ℕ) :
      wordCount (fun n ↦ (d n).val) (fun i ↦ (w i).val) N = count d w N := by
    unfold wordCount count
    congr 1
    apply filter_congr
    intro m _
    exact (forall_congr' fun i ↦ (ZMod.val_injective 2).eq_iff).trans funext_iff.symm
  constructor
  · intro h L w hw
    let u : Word L := fun i ↦ (w i : Bit)
    have hu : (fun i ↦ (u i).val) = w := funext fun i ↦ by simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt (hw i)]
    rw [← hu]
    simpa only [hc, Nat.cast_ofNat] using h L u
  · intro h L w
    simpa only [hc, Nat.cast_ofNat] using h L (fun i ↦ (w i).val) (fun i ↦ (w i).val_lt)

/-- Digit stream formed by reducing each odd-prime gap modulo four and dividing by two. -/
noncomputable def gapDigit (n : ℕ) : ℕ := ((oddPrime (n + 1) - oddPrime n) % 4) / 2

/-- The actual prime gap indicator is the binary difference of consecutive Rokicki digits. -/
theorem delta_rokickiDigit (n : ℕ) :
    (delta (fun i ↦ (rokickiDigit i : Bit)) n).val = gapDigit n := by
  have h := rokickiDigit_le_one n
  have h' := rokickiDigit_le_one (n + 1)
  rw [gapDigit, oddPrime_succ_sub_mod_four_eq_ite_rokickiDigit, delta]
  generalize rokickiDigit n = a at *
  generalize rokickiDigit (n + 1) = b at *
  interval_cases a <;> interval_cases b <;> decide

/-- Prime-gap normality and normality of the original number are equivalent. -/
theorem isNormalSeq_gapDigit_iff : IsNormalSeq 2 gapDigit ↔ rokickiConstant.IsNormal 2 := by
  let d := fun n ↦ (rokickiDigit n : Bit)
  have hd : (fun n ↦ (d n).val) = rokickiDigit := by
    funext n
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (rokickiDigit_le_one n))]
  rw [isNormal_rokickiConstant_iff_isNormalSeq, ← hd, ← normal_iff_isNormalSeq]
  rw [← normal_delta_iff, normal_iff_isNormalSeq]
  exact congrArg (IsNormalSeq 2) (funext fun n ↦ (delta_rokickiDigit n).symm) |>.to_iff

/-- A period of binary differences gives a period of twice that length for the original bits. -/
theorem eventuallyPeriodic_of_delta {d : ℕ → Bit} {p : ℕ}
    (h : Function.EventuallyPeriodic (delta d) p) : Function.EventuallyPeriodic d (p + p) := by
  obtain ⟨N, hN⟩ := h.exists_forall_le
  have hi (i : ℕ) : d (N + i + p) - d (N + i) = d (N + p) - d N := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd := hN (N + i) (by omega)
      dsimp [delta] at hd
      rw [show N + i + p + 1 = N + (i + 1) + p by omega] at hd
      change d (N + (i + 1) + p) - d (N + i + 1) = _
      linear_combination hd + ih
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₂ := hi (i + p)
  rw [← Nat.add_assoc N i p] at h₂
  have hz (b : Bit) : b + b = 0 := by
    have := CharP.cast_eq_zero Bit 2
    simpa [two_mul] using congrArg (fun x : Bit ↦ x * b) this
  rw [← Nat.add_assoc]
  linear_combination hi i + h₂ + hz (d (N + p) - d N)

private theorem gapDigit_le_one (n : ℕ) : gapDigit n ≤ 1 := by
  rw [← delta_rokickiDigit]
  exact Nat.le_of_lt_succ (ZMod.val_lt _)

/-- Prime gap bits are not eventually periodic, since periodic gap bits would force
periodic Rokicki digits. -/
theorem not_eventuallyPeriodic_gapDigit {p : ℕ} (hp : 0 < p) :
    ¬ Function.EventuallyPeriodic gapDigit p := by
  intro h
  let d := fun i ↦ (rokickiDigit i : Bit)
  have hd : Function.EventuallyPeriodic (delta d) p := h.mono fun n hn ↦ by
    apply ZMod.val_injective 2
    simpa [d, delta_rokickiDigit] using hn
  apply not_eventuallyPeriodic_rokickiDigit (p := p + p) (by omega)
  apply (eventuallyPeriodic_of_delta hd).mono
  intro n hn
  have he := congrArg ZMod.val hn
  simpa [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (rokickiDigit_le_one _))] using he

/-- Binary real number whose digits record the odd-prime gaps modulo four. -/
noncomputable def gapConstant : ℝ := ∑' k : ℕ, (gapDigit k : ℝ) / 2 ^ (k + 1)

/-- The prime-gap indicator real number is irrational. -/
theorem irrational_gapConstant : Irrational gapConstant :=
  irrational_tsum_div_two_pow gapDigit_le_one fun _ hp ↦ not_eventuallyPeriodic_gapDigit hp

/-- Binary normality of the gap-indicator number is equivalent to binary normality of ρ. -/
theorem isNormal_gapConstant_iff : gapConstant.IsNormal 2 ↔ rokickiConstant.IsNormal 2 := by
  rw [← isNormalSeq_gapDigit_iff]
  constructor
  · intro h
    have h₁ : ∀ n, binaryTail gapDigit n < 1 := by
      apply binaryTail_lt_one gapDigit_le_one
      intro N
      by_contra! he
      apply not_eventuallyPeriodic_gapDigit (p := 1) (by decide)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by rw [he n hn, he (n + 1) (by omega)]⟩
    exact (isUniformlyDistributedModOne_two_pow_mul_tsum_iff gapDigit_le_one h₁).mp
      h.isUniformlyDistributedModOne_two_pow_mul
  · intro h
    exact ⟨gapDigit, fun n ↦ Nat.lt_succ_of_le (gapDigit_le_one n), by simp [gapConstant], h⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.isNormal_gapConstant_iff
#print axioms RokickiConstant.GapWords.irrational_gapConstant
