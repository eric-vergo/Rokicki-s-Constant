/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.BlockComplexity

/-! # Factor complexity under an affine relation between two readings of one binary word -/

open Real Finset Filter Topology
namespace RokickiConstant.CrossBase

/-- View a natural-valued zero-one stream as a word on the binary alphabet. -/
def digits (d : ℕ → ℕ) (hd : ∀ j, d j ≤ 1) (n : ℕ) : Fin 2 :=
  ⟨d n, Nat.lt_succ_of_le (hd n)⟩

private noncomputable def code (d : ℕ → ℕ) (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => b * code d b n L + d (n + L)

private theorem code_congr {d : ℕ → ℕ} {b n m L : ℕ}
    (h : ∀ j < L, d (n + j) = d (m + j)) :
    code d b n L = code d b m L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [code, code, ih (fun j hj ↦ h j (by omega)), h L (by omega)]

private theorem block_eq_of_code {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {n m L : ℕ} (h : code d 2 n L = code d 2 m L) :
    BinarySeq.factor (digits d hd) L n = BinarySeq.factor (digits d hd) L m := by
  have hh : ∀ j < L, d (n + j) = d (m + j) := by
    induction L with
    | zero => simp
    | succ L ih =>
      simp only [code] at h
      have ha := hd (n + L)
      have hb := hd (m + L)
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
      · omega
      · exact ih (by omega) j hj
  funext j
  exact Fin.ext (hh j j.isLt)

private theorem prefix_tail {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {b : ℕ} (hb : 2 ≤ b) (n L : ℕ) :
    (b : ℝ) ^ L * expansionTail b d n =
      code d b n L + expansionTail b d (n + L) := by
  induction L with
  | zero => simp [code]
  | succ L ih =>
    have h := expansionTail_succ hb (fun j ↦ (hd j).trans_lt hb) (n + L)
    rw [Nat.add_succ, code, pow_succ]
    push_cast
    linear_combination (b : ℝ) * ih - h

private theorem bounded_carry {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (h : (A : ℝ) + B * binaryTail d 0 = C * expansionTail (2 ^ k) d 0)
    (n : ℕ) :
    ∃ z : ℤ, |z| ≤ |B| + |C| * (2 : ℤ) ^ k ∧
      (B : ℝ) * expansionTail 2 d n -
        C * 2 ^ (n % k) * expansionTail (2 ^ k) d (n / k) = z := by
  let b := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  let l := n / k
  let s := n % k
  have hpow : (2 : ℝ) ^ n = 2 ^ s * (b : ℝ) ^ l := by
    dsimp [s,b,l]; push_cast; rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  let z := C * 2 ^ s * code d b 0 l - (2 : ℤ) ^ n * A - B * code d 2 0 n
  have hbin := prefix_tail hd (by decide : 2 ≤ 2) 0 n
  have hs := prefix_tail hd hb 0 l
  have hr : (A : ℝ) + B * expansionTail 2 d 0 = C * expansionTail b d 0 := by
    exact h
  simp only [Nat.zero_add] at hbin hs
  have he : (B : ℝ) * expansionTail 2 d n -
      C * 2 ^ s * expansionTail b d l = z := by
    dsimp [z]; push_cast
    linear_combination (2 : ℝ) ^ n * hr - B * hbin + C * 2 ^ s * hs +
      C * expansionTail b d 0 * hpow
  refine ⟨z, ?_, he⟩
  have hx := expansionTail_mem_Icc (by decide : 2 ≤ 2) (fun j ↦ (hd j).trans_lt (by decide)) n
  have hy := expansionTail_mem_Icc hb (fun j ↦ (hd j).trans_lt hb) l
  have hle : (2 : ℝ) ^ s ≤ b := by
    dsimp [b]; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mod_lt n (by omega : 0 < k)).le)
  have hh : |(z : ℝ)| ≤ |(B : ℝ)| + |(C : ℝ)| * b := by
    rw [← he]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ s)]
    apply add_le_add
    · simpa using mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (B : ℝ))
    · calc
        _ ≤ (|(C : ℝ)| * 2 ^ s) * 1 := mul_le_mul_of_nonneg_left hy.2 (by positivity)
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  dsimp [b] at hh
  exact_mod_cast hh

/-- The carry transfer restricted to two families of actual factors. Each long word must
have a start whose compressed short word belongs to the designated short family. -/
theorem card_mul_le_of_starts {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * binaryTail d 0 = C * expansionTail (2 ^ k) d 0) (L : ℕ)
    (S : Set (Fin (k * L) → Fin 2)) (T : Set (Fin L → Fin 2))
    (starts : ∀ w : S, ∃ n, BinarySeq.factor (digits d hd) (k * L) n = w.val ∧ BinarySeq.factor (digits d hd) L (n / k) ∈ T) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    Nat.card S ≤ k * (2 * K + 1).toNat ^ 2 * Nat.card T := by
  classical
  let K : ℤ := |B| + |C| * 2 ^ k
  let I := Finset.Icc (-K) K
  choose z hz he using bounded_carry hd hk hr
  let c (n : ℕ) : I := ⟨z n, Finset.mem_Icc.mpr (abs_le.mp (hz n))⟩
  let phase (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ (by omega)⟩
  let b := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  have hid (n : ℕ) : (B : ℝ) * (code d 2 n (k * L) : ℕ) =
      (C : ℝ) * 2 ^ (n % k) * (code d b (n / k) L : ℕ) + 2 ^ (k * L) * (z n : ℝ) -
        z (n + k * L) := by
    have h₁ := he n
    have h₂ := he (n + k * L)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < k)] at h₂
    have h₃ := prefix_tail hd (by decide : 2 ≤ 2) n (k * L)
    have h₄ := prefix_tail hd hb (n / k) L
    have hp : (b : ℝ) ^ L = 2 ^ (k * L) := by simp [b, pow_mul]
    rw [hp] at h₄
    change (B : ℝ) * _ - C * 2 ^ (n % k) * expansionTail b d _ = _ at h₁ h₂
    linear_combination (2 : ℝ) ^ (k * L) * h₁ - h₂ - B * h₃ + C * 2 ^ (n % k) * h₄
  let start (w : S) : ℕ := (starts w).choose
  let tag (w : S) : Fin k × T × I × I :=
    let n := start w
    (phase n, ⟨BinarySeq.factor (digits d hd) L (n / k), (starts w).choose_spec.2⟩, c n, c (n + k * L))
  have hinj : Function.Injective tag := by
    intro u v huv
    let n := start u
    let m := start v
    have hphase : n % k = m % k := congrArg (fun t ↦ (t.1 : Fin k).val) huv
    have hshort : BinarySeq.factor (digits d hd) L (n / k) = BinarySeq.factor (digits d hd) L (m / k) :=
      congrArg (fun t ↦ t.2.1.val) huv
    have hc : z n = z m := congrArg (fun t ↦ t.2.2.1.val) huv
    have hc' : z (n + k * L) = z (m + k * L) := congrArg (fun t ↦ t.2.2.2.val) huv
    have hs : code d b (n / k) L = code d b (m / k) L := by
      apply code_congr
      intro j hj
      exact congrArg Fin.val (congrFun hshort ⟨j,hj⟩)
    have h := hid n
    rw [hphase, hs, hc, hc', ← hid m] at h
    have heq : code d 2 n (k * L) = code d 2 m (k * L) := by
      exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hB : (B : ℝ) ≠ 0) h)
    exact Subtype.ext <| (starts u).choose_spec.1.symm.trans ((block_eq_of_code hd heq).trans (starts v).choose_spec.1)
  have hcard := Fintype.card_le_of_injective tag hinj
  have hI : I.card = (2 * K + 1).toNat := by
    dsimp [I]
    rw [Int.card_Icc]
    congr 1
    ring
  simpa [Nat.card_eq_fintype_card, hI, K, pow_two, mul_comm, mul_left_comm,
    mul_assoc] using hcard

/-- A constant-factor dilation bound for a monotone integer sequence implies a
polynomial upper bound at every positive length. -/
theorem polynomial_bound_of_dilation_of_le_pow {P : ℕ → ℕ} (hP : Monotone P) {k M e : ℕ}
    (hk : 2 ≤ k) (he : M ≤ k ^ e) (h : ∀ L, P (k * L) ≤ M * P L) :
    ∀ L : ℕ, 0 < L → P L ≤ (M * P 1) * L ^ e := by
  have hpow (j : ℕ) : P (k ^ j) ≤ M ^ j * P 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ' M, mul_assoc]
      exact (h _).trans (Nat.mul_le_mul_left _ ih)
  intro L hL
  let j := Nat.log k L
  have hj : k ^ j ≤ L := Nat.pow_log_le_self k hL.ne'
  have hMj : M ^ j ≤ L ^ e := by
    calc
      _ ≤ (k ^ e) ^ j := Nat.pow_le_pow_left he j
      _ = (k ^ j) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left hj e
  calc
    P L ≤ P (k ^ (j + 1)) := hP (Nat.lt_pow_succ_log_self (by omega : 1 < k) L).le
    _ ≤ M ^ (j + 1) * P 1 := hpow _
    _ = (M * P 1) * M ^ j := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hMj

/-- A constant-factor dilation bound for a monotone integer sequence implies a
polynomial upper bound at every positive length. -/
theorem polynomial_bound_of_dilation {P : ℕ → ℕ} (hP : Monotone P) {k M : ℕ}
    (hk : 2 ≤ k) (h : ∀ L, P (k * L) ≤ M * P L) :
    ∀ L : ℕ, 0 < L → P L ≤ (M * P 1) * L ^ M :=
  polynomial_bound_of_dilation_of_le_pow hP hk
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk M)) h

/-- A rational affine relation with nonzero binary coefficient bounds the number of distinct
length-kL words by a fixed multiple of the number of distinct length-L words. -/
theorem complexity_mul_le_of_relation {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {A B C : ℤ} (hB : B ≠ 0)
    (hr : (A : ℝ) + B * binaryTail d 0 = C * expansionTail (2 ^ k) d 0) (L : ℕ) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    BinarySeq.complexity (digits d hd) (k * L) ≤
      k * (2 * K + 1).toNat ^ 2 * BinarySeq.complexity (digits d hd) L := by
  apply card_mul_le_of_starts hd hk hB hr L (Set.range _) (Set.range _)
  rintro ⟨_, n, rfl⟩
  exact ⟨n, rfl, n / k, rfl⟩

/-- Every word satisfying the affine relation has at most polynomial full factor growth. -/
theorem polynomial_complexity_of_relation {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {A B C : ℤ} (hB : B ≠ 0)
    (hr : (A : ℝ) + B * binaryTail d 0 = C * expansionTail (2 ^ k) d 0) :
    ∃ D e : ℕ, ∀ L, 0 < L → BinarySeq.complexity (digits d hd) L ≤ D * L ^ e := by
  have hmono : Monotone (BinarySeq.complexity (digits d hd)) :=
    monotone_nat_of_le_succ fun n ↦ by have := BinarySeq.complexity_add_card_le (a := digits d hd) n; omega
  exact ⟨_, _, polynomial_bound_of_dilation hmono hk (complexity_mul_le_of_relation hd hk hB hr)⟩

/-- A word whose two readings satisfy a nontrivial affine relation cannot be normal. -/
theorem not_isNormalSeq_of_relation {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    {A B C : ℤ} (hB : B ≠ 0)
    (hr : (A : ℝ) + B * binaryTail d 0 = C * expansionTail (2 ^ k) d 0) : ¬ IsNormalSeq 2 d := by
  intro hn
  obtain ⟨D, e, h⟩ := polynomial_complexity_of_relation hd hk hB hr
  have hmax (L : ℕ) : BinarySeq.complexity (digits d hd) L = 2 ^ L := by
    have hs : Function.Surjective (BinarySeq.factor (digits d hd) L) := by
      intro w
      obtain ⟨n, h⟩ := hn.exists_forall_eq (fun i ↦ (w i).val) (fun i ↦ (w i).isLt)
      exact ⟨n, funext fun i ↦ Fin.ext (h i)⟩
    simp [BinarySeq.complexity, Set.range_eq_univ.mpr hs, Nat.card_eq_fintype_card]
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).const_mul (D : ℝ)
  simp only [mul_zero] at ht
  obtain ⟨L, hL, hl⟩ := ((eventually_ge_atTop 1).and (ht (gt_mem_nhds zero_lt_one))).exists
  have hb := h L hL
  rw [hmax] at hb
  change (D : ℝ) * ((L : ℝ) ^ e / 2 ^ L) < 1 at hl
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hl
  exact (not_lt_of_ge (by exact_mod_cast hb : (D : ℝ) * L ^ e ≥ 2 ^ L)) hl

/-- The spectrum example at 43/30 has polynomial word complexity and is non-normal. -/
theorem polynomial_complexity_and_not_isNormalSeq_of_fortyThreeThirtieths {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ 1) (hr : 3 * binaryTail d 0 - expansionTail 4 d 0 = (43 : ℝ) / 30) :
    (∃ D e : ℕ, ∀ L, 0 < L → BinarySeq.complexity (digits d hd) L ≤ D * L ^ e) ∧
      ¬ IsNormalSeq 2 d := by
  have h : ((-43 : ℤ) : ℝ) + (90 : ℤ) * binaryTail d 0 = (30 : ℤ) * expansionTail (2 ^ 2) d 0 := by
    norm_num at hr ⊢
    linarith
  exact ⟨polynomial_complexity_of_relation hd (by decide : 2 ≤ 2) (by decide) h,
    not_isNormalSeq_of_relation hd (by decide : 2 ≤ 2) (by decide) h⟩

/-- An explicit exponent for every representation of 43/30 by the two readings. -/
theorem complexity_le_of_fortyThreeThirtieths {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1)
    (hr : 3 * binaryTail d 0 - expansionTail 4 d 0 = (43 : ℝ) / 30) {L : ℕ} (hL : 0 < L) :
    BinarySeq.complexity (digits d hd) L ≤ 708964 * L ^ 19 := by
  let P := BinarySeq.complexity (digits d hd)
  have hmono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    have := BinarySeq.complexity_add_card_le (a := digits d hd) n
    dsimp [P]
    omega
  have h : ((-43 : ℤ) : ℝ) + (90 : ℤ) * binaryTail d 0 = (30 : ℤ) * expansionTail (2 ^ 2) d 0 := by
    norm_num at hr ⊢
    linarith
  have hdil (j : ℕ) : P (2 * j) ≤ 354482 * P j := by
    have ht := complexity_mul_le_of_relation hd (by decide : 2 ≤ 2) (by decide) h j
    norm_num at ht
    exact ht
  have hbound := polynomial_bound_of_dilation_of_le_pow hmono (le_refl 2)
    (by decide : 354482 ≤ 2 ^ 19) hdil L hL
  have hone : P 1 ≤ 2 := by
    have he := Nat.card_le_card_of_injective
      (Subtype.val : Set.range (BinarySeq.factor (digits d hd) 1) → (Fin 1 → Fin 2)) Subtype.val_injective
    exact he.trans_eq (by simp : Nat.card (Fin 1 → Fin 2) = 2)
  exact hbound.trans (Nat.mul_le_mul_right _ (by omega))

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.polynomial_complexity_and_not_isNormalSeq_of_fortyThreeThirtieths
