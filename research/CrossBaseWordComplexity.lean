/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.BlockComplexity
import research.RecurrentPrimeWords
import Mathlib.RingTheory.Localization.Module

/-! # Cross-base relations impose polynomial growth on binary factor complexity -/

open Real Finset Filter Topology

namespace RokickiConstant.CrossBase

/-- The conditional independence target uses the actual prime-word counts. -/
def SuperpolynomialPrimeWords : Prop :=
  ∀ C e : ℕ, ∃ L : ℕ, 0 < L ∧ C * L ^ e < primeBlockComplexity L

/-- Exact finite transfer at lengths L and kL from any integer affine relation. -/
def wordComplexityTransfer : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A B C : ℤ, B ≠ 0 →
    (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k) →
      ∃ M : ℕ, ∀ L, primeBlockComplexity (k * L) ≤ M * primeBlockComplexity L

private noncomputable def code (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => b * code b n L + rokickiDigit (n + L)

private theorem code_congr {b n m L : ℕ}
    (h : ∀ j < L, rokickiDigit (n + j) = rokickiDigit (m + j)) :
    code b n L = code b m L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [code, code, ih (fun j hj ↦ h j (by omega)), h L (by omega)]

private theorem block_eq_of_code {n m L : ℕ} (h : code 2 n L = code 2 m L) :
    primeBlock L n = primeBlock L m := by
  have hh : ∀ j < L, rokickiDigit (n + j) = rokickiDigit (m + j) := by
    induction L with
    | zero => simp
    | succ L ih =>
      simp only [code] at h
      have ha := rokickiDigit_le_one (n + L)
      have hb := rokickiDigit_le_one (m + L)
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
      · omega
      · exact ih (by omega) j hj
  funext j
  exact Fin.ext (hh j j.isLt)

private theorem prefix_tail {b : ℕ} (hb : 2 ≤ b) (n L : ℕ) :
    (b : ℝ) ^ L * expansionTail b rokickiDigit n =
      code b n L + expansionTail b rokickiDigit (n + L) := by
  induction L with
  | zero => simp [code]
  | succ L ih =>
    have h := expansionTail_succ hb (fun j ↦ (rokickiDigit_le_one j).trans_lt hb) (n + L)
    rw [Nat.add_succ, code, pow_succ]
    push_cast
    linear_combination (b : ℝ) * ih - h

private theorem bounded_carry {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (h : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k))
    (n : ℕ) :
    ∃ z : ℤ, |z| ≤ |B| + |C| * (2 : ℤ) ^ k ∧
      (B : ℝ) * expansionTail 2 rokickiDigit n -
        C * 2 ^ (n % k) * expansionTail (2 ^ k) rokickiDigit (n / k) = z := by
  let b := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  let l := n / k
  let s := n % k
  have hpow : (2 : ℝ) ^ n = 2 ^ s * (b : ℝ) ^ l := by
    dsimp [s,b,l]; push_cast; rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  let z := C * 2 ^ s * code b 0 l - (2 : ℤ) ^ n * A - B * code 2 0 n
  have hbin := prefix_tail (by decide : 2 ≤ 2) 0 n
  have hs := prefix_tail hb 0 l
  have hr : (A : ℝ) + B * expansionTail 2 rokickiDigit 0 = C * expansionTail b rokickiDigit 0 := by
    simpa [expansionTail_zero, rokickiConstant, rokickiConstantBase, b] using h
  simp only [Nat.zero_add] at hbin hs
  have he : (B : ℝ) * expansionTail 2 rokickiDigit n -
      C * 2 ^ s * expansionTail b rokickiDigit l = z := by
    dsimp [z]; push_cast
    linear_combination (2 : ℝ) ^ n * hr - B * hbin + C * 2 ^ s * hs +
      C * expansionTail b rokickiDigit 0 * hpow
  refine ⟨z, ?_, he⟩
  have hx := expansionTail_mem_Icc (by decide : 2 ≤ 2) (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide)) n
  have hy := expansionTail_mem_Icc hb (fun j ↦ (rokickiDigit_le_one j).trans_lt hb) l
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
private theorem card_mul_le_of_starts {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) (L : ℕ)
    (S : Set (Fin (k * L) → Fin 2)) (T : Set (Fin L → Fin 2))
    (starts : ∀ w : S, ∃ n, primeBlock (k * L) n = w.val ∧ primeBlock L (n / k) ∈ T) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    Nat.card S ≤ k * (2 * K + 1).toNat ^ 2 * Nat.card T := by
  classical
  let K : ℤ := |B| + |C| * 2 ^ k
  let I := Finset.Icc (-K) K
  choose z hz he using bounded_carry hk hr
  let c (n : ℕ) : I := ⟨z n, Finset.mem_Icc.mpr (abs_le.mp (hz n))⟩
  let phase (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ (by omega)⟩
  let b := 2 ^ k
  have hb : 2 ≤ b := Nat.le_self_pow (by omega) _
  have hid (n : ℕ) : (B : ℝ) * (code 2 n (k * L) : ℕ) =
      (C : ℝ) * 2 ^ (n % k) * (code b (n / k) L : ℕ) + 2 ^ (k * L) * (z n : ℝ) -
        z (n + k * L) := by
    have h₁ := he n
    have h₂ := he (n + k * L)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < k)] at h₂
    have h₃ := prefix_tail (by decide : 2 ≤ 2) n (k * L)
    have h₄ := prefix_tail hb (n / k) L
    have hp : (b : ℝ) ^ L = 2 ^ (k * L) := by simp [b, pow_mul]
    rw [hp] at h₄
    change (B : ℝ) * _ - C * 2 ^ (n % k) * expansionTail b rokickiDigit _ = _ at h₁ h₂
    linear_combination (2 : ℝ) ^ (k * L) * h₁ - h₂ - B * h₃ + C * 2 ^ (n % k) * h₄
  let start (w : S) : ℕ := (starts w).choose
  let tag (w : S) : Fin k × T × I × I :=
    let n := start w
    (phase n, ⟨primeBlock L (n / k), (starts w).choose_spec.2⟩, c n, c (n + k * L))
  have hinj : Function.Injective tag := by
    intro u v huv
    let n := start u
    let m := start v
    have hphase : n % k = m % k := congrArg (fun t ↦ (t.1 : Fin k).val) huv
    have hshort : primeBlock L (n / k) = primeBlock L (m / k) :=
      congrArg (fun t ↦ t.2.1.val) huv
    have hc : z n = z m := congrArg (fun t ↦ t.2.2.1.val) huv
    have hc' : z (n + k * L) = z (m + k * L) := congrArg (fun t ↦ t.2.2.2.val) huv
    have hs : code b (n / k) L = code b (m / k) L := by
      apply code_congr
      intro j hj
      exact congrArg Fin.val (congrFun hshort ⟨j,hj⟩)
    have h := hid n
    rw [hphase, hs, hc, hc', ← hid m] at h
    have heq : code 2 n (k * L) = code 2 m (k * L) := by
      exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hB : (B : ℝ) ≠ 0) h)
    exact Subtype.ext <| (starts u).choose_spec.1.symm.trans ((block_eq_of_code heq).trans (starts v).choose_spec.1)
  have hcard := Fintype.card_le_of_injective tag hinj
  have hI : I.card = (2 * K + 1).toNat := by
    dsimp [I]
    rw [Int.card_Icc]
    congr 1
    ring
  simpa [Nat.card_eq_fintype_card, hI, K, pow_two, mul_comm, mul_left_comm,
    mul_assoc] using hcard

/-- The short word, the index phase, and the two bounded integer carries determine
the whole binary word of length kL. -/
theorem primeBlockComplexity_mul_le_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) (L : ℕ) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    primeBlockComplexity (k * L) ≤ k * (2 * K + 1).toNat ^ 2 * primeBlockComplexity L := by
  apply card_mul_le_of_starts hk hB hr L (Set.range _) (Set.range _)
  rintro ⟨_, n, rfl⟩
  exact ⟨n, rfl, n / k, rfl⟩

/-- Number of length-L words recurring at arbitrarily late odd-prime starts. -/
noncomputable def recurrentPrimeBlockComplexity (L : ℕ) : ℕ :=
  Nat.card {w : Fin L → Fin 2 | ∃ᶠ n in atTop, primeBlock L n = w}

/-- The same finite transfer applies to recurrent words with the same constant. -/
theorem recurrentPrimeBlockComplexity_mul_le_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) (L : ℕ) :
    let K := |B| + |C| * (2 : ℤ) ^ k
    recurrentPrimeBlockComplexity (k * L) ≤
      k * (2 * K + 1).toNat ^ 2 * recurrentPrimeBlockComplexity L := by
  apply card_mul_le_of_starts hk hB hr L _ _
  intro w
  obtain ⟨N, hN⟩ := BinarySeq.exists_range_suffix_eq_recurrentFactors
    (fun n ↦ primeBlock 1 n 0) L
  obtain ⟨n, hn, he⟩ := frequently_atTop.1 w.property (k * N)
  refine ⟨n, he, ?_⟩
  change primeBlock L (n / k) ∈ BinarySeq.recurrentFactors (fun j ↦ primeBlock 1 j 0) L
  rw [← hN]
  have hn' : N ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hn)
  refine ⟨n / k - N, funext fun i ↦ ?_⟩
  change primeBlock 1 (N + (n / k - N + i.val)) 0 = primeBlock 1 (n / k + i.val) 0
  congr 1
  omega

/-- The finite transfer factor is independent of the length and of the constant term. -/
theorem wordComplexityTransfer_proof : wordComplexityTransfer := by
  intro k hk A B C hB hr
  exact ⟨_, primeBlockComplexity_mul_le_of_relation hk hB hr⟩

/-- A constant-factor dilation bound for a monotone integer sequence implies a
polynomial upper bound at every positive length. -/
theorem polynomial_bound_of_dilation {P : ℕ → ℕ} (hP : Monotone P) {k M : ℕ}
    (hk : 2 ≤ k) (h : ∀ L, P (k * L) ≤ M * P L) :
    ∀ L : ℕ, 0 < L → P L ≤ (M * P 1) * L ^ M := by
  have hpow (j : ℕ) : P (k ^ j) ≤ M ^ j * P 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ' M, mul_assoc]
      exact (h _).trans (Nat.mul_le_mul_left _ ih)
  intro L hL
  let j := Nat.log k L
  have hj : k ^ j ≤ L := Nat.pow_log_le_self k hL.ne'
  have hm : M ≤ k ^ M := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hk M)
  have hMj : M ^ j ≤ L ^ M := by
    calc
      _ ≤ (k ^ M) ^ j := Nat.pow_le_pow_left hm j
      _ = (k ^ j) ^ M := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left hj M
  calc
    P L ≤ P (k ^ (j + 1)) := hP (Nat.lt_pow_succ_log_self (by omega : 1 < k) L).le
    _ ≤ M ^ (j + 1) * P 1 := hpow _
    _ = (M * P 1) * M ^ j := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hMj

/-- An affine relation with a nonzero binary coefficient bounds the factor complexity
of the original prime words by one polynomial. -/
theorem polynomial_primeBlockComplexity_of_relation {k : ℕ} (hk : 2 ≤ k) {A B C : ℤ}
    (hB : B ≠ 0) (h : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) :
    ∃ D e : ℕ, ∀ L : ℕ, 0 < L → primeBlockComplexity L ≤ D * L ^ e := by
  obtain ⟨M, hM⟩ := wordComplexityTransfer_proof k hk A B C hB h
  exact ⟨_, _, polynomial_bound_of_dilation (monotone_nat_of_le_succ fun n ↦
    (primeBlockComplexity_lt_succ n).le) hk hM⟩

private theorem linearIndependent_of_no_relation {k : ℕ} (hk : 2 ≤ k)
    (hnr : ∀ A B C : ℤ, B ≠ 0 →
      (A : ℝ) + B * rokickiConstant ≠ C * rokickiConstantBase (2 ^ k)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zsmul_eq_mul, mul_one] at hg
  have h1 : g 1 = 0 := by
    by_contra hn
    have hh : (g 0 : ℝ) + g 1 * rokickiConstant = (-(g 2) : ℤ) * rokickiConstantBase (2 ^ k) := by
      push_cast; linarith
    exact hnr _ _ _ hn hh
  rw [h1, Int.cast_zero, zero_mul, add_zero] at hg
  have h2 : g 2 = 0 := by
    by_contra hn
    apply irrational_rokickiConstantBase (b := 2 ^ k) (Nat.le_self_pow (by omega) _)
    refine ⟨-(g 0 : ℚ) / g 2, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hn : (g 2 : ℝ) ≠ 0)).2
    linarith
  have h0 : g 0 = 0 := by simpa [h2] using hg
  intro i
  fin_cases i <;> assumption

/-- Unbounded doubling ratios alone give independence at every fixed dilation k ≥ 2. -/
theorem linearIndependent_of_unbounded_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  apply linearIndependent_of_no_relation hk
  intro A B C hB hr
  obtain ⟨M, hM⟩ := wordComplexityTransfer_proof _ hk _ _ _ hB hr
  obtain ⟨L, hl⟩ := hc M
  have hmono := monotone_nat_of_le_succ fun n ↦ (primeBlockComplexity_lt_succ n).le
  exact (hM L).not_gt (hl.trans_le (hmono (Nat.mul_le_mul_right L hk)))

/-- Restricting a recurrent longer factor to its prefix covers all recurrent shorter factors. -/
theorem monotone_recurrentPrimeBlockComplexity : Monotone recurrentPrimeBlockComplexity := by
  intro L H hLH
  let R (l : ℕ) := {w : Fin l → Fin 2 | ∃ᶠ n in atTop, primeBlock l n = w}
  let restrict (w : Fin H → Fin 2) (i : Fin L) := w (Fin.castLE hLH i)
  let f (w : R H) : R L := ⟨restrict w.val, w.property.mono fun n he ↦
    show primeBlock L n = restrict w.val from congrArg restrict he⟩
  apply Nat.card_le_card_of_surjective f
  intro w
  obtain ⟨N, hN⟩ := BinarySeq.exists_range_suffix_eq_recurrentFactors
    (fun n ↦ primeBlock 1 n 0) H
  obtain ⟨n, hn, he⟩ := frequently_atTop.1 w.property N
  have hr : primeBlock H n ∈ BinarySeq.recurrentFactors (fun j ↦ primeBlock 1 j 0) H := by
    rw [← hN]
    refine ⟨n - N, funext fun i ↦ ?_⟩
    change primeBlock 1 (N + (n - N + i.val)) 0 = primeBlock 1 (n + i.val) 0
    congr 1
    omega
  exact ⟨⟨primeBlock H n, hr⟩, Subtype.ext he⟩

/-- An affine relation forces polynomial growth even for the recurrent-word counts. -/
theorem polynomial_bound_recurrentPrimeBlockComplexity_of_relation {k : ℕ} (hk : 2 ≤ k)
    {A B C : ℤ} (hB : B ≠ 0)
    (hr : (A : ℝ) + B * rokickiConstant = C * rokickiConstantBase (2 ^ k)) :
    ∃ D e : ℕ, ∀ L : ℕ, 0 < L → recurrentPrimeBlockComplexity L ≤ D * L ^ e :=
  ⟨_, _, polynomial_bound_of_dilation monotone_recurrentPrimeBlockComplexity hk
    (recurrentPrimeBlockComplexity_mul_le_of_relation hk hB hr)⟩

/-- Unbounded doubling of the recurrent prime words suffices for every k ≥ 2. -/
theorem linearIndependent_of_unbounded_recurrent_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ,
      M * recurrentPrimeBlockComplexity L < recurrentPrimeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] := by
  apply linearIndependent_of_no_relation hk
  intro A B C hB hr
  let K := |B| + |C| * (2 : ℤ) ^ k
  obtain ⟨L, hl⟩ := hc (k * (2 * K + 1).toNat ^ 2)
  have hM := recurrentPrimeBlockComplexity_mul_le_of_relation hk hB hr L
  exact hM.not_gt (hl.trans_le (monotone_recurrentPrimeBlockComplexity (Nat.mul_le_mul_right L hk)))

/-- Superpolynomial complexity forces unbounded doubling ratios. -/
theorem unbounded_doubling_of_superpolynomialPrimeWords (hc : SuperpolynomialPrimeWords) :
    ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L) := by
  intro M
  by_contra! h
  have hP := polynomial_bound_of_dilation (monotone_nat_of_le_succ fun n ↦
    (primeBlockComplexity_lt_succ n).le) (le_refl 2) h
  obtain ⟨L,hL,hl⟩ := hc _ M
  exact (hP L hL).not_gt hl

/-- Superpolynomial prime-word complexity would give rational linear independence
of one, the original binary constant and the base-2ᵏ reading. -/
theorem linearIndependent_of_superpolynomialPrimeWords {k : ℕ} (hk : 2 ≤ k)
    (hc : SuperpolynomialPrimeWords) :
    LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)] :=
  linearIndependent_of_unbounded_doubling hk (unbounded_doubling_of_superpolynomialPrimeWords hc)

/-- Base-two normality would give the maximal prime-word complexity at every length. -/
theorem primeBlockComplexity_of_isNormal (h : rokickiConstant.IsNormal 2) (L : ℕ) :
    primeBlockComplexity L = 2 ^ L := by
  classical
  have hs : Function.Surjective (primeBlock L) := by
    intro w
    obtain ⟨n, hn⟩ := (isNormal_rokickiConstant_iff_isNormalSeq.mp h).exists_forall_eq
      (fun j ↦ (w j).val) (fun j ↦ (w j).isLt)
    exact ⟨n, funext fun j ↦ Fin.ext (hn j)⟩
  simp [primeBlockComplexity, Set.range_eq_univ.mpr hs, Nat.card_eq_fintype_card]

private theorem linearIndependent_digitSeries_of_real {k : ℕ}
    (hl : LinearIndependent ℚ ![(1 : ℝ), rokickiConstant, rokickiConstantBase (2 ^ k)]) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  let f : ℝ →ₗ[ℚ] ℂ := Complex.ofRealAm.toLinearMap.restrictScalars ℚ
  have hf : Function.Injective f := Complex.ofReal_injective
  have hm := hl.map' f (LinearMap.ker_eq_bot.mpr hf)
  convert hm using 1
  funext i
  fin_cases i
  · rfl
  · simpa [f, one_div, digitSeries_inv_natCast, rokickiConstantBase, rokickiConstant] using
      digitSeries_inv_natCast 2
  · simpa [f] using digitSeries_inv_natCast (2 ^ k)

/-- An exact statement about the complex generating function values F(1/2) and F(2⁻ᵏ). -/
theorem linearIndependent_digitSeries_of_unbounded_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ, M * primeBlockComplexity L < primeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  exact linearIndependent_digitSeries_of_real (linearIndependent_of_unbounded_doubling hk hc)

/-- Independence of the two series values and one from unbounded recurrent-word doubling. -/
theorem linearIndependent_digitSeries_of_unbounded_recurrent_doubling {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ M : ℕ, ∃ L : ℕ,
      M * recurrentPrimeBlockComplexity L < recurrentPrimeBlockComplexity (2 * L)) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] :=
  linearIndependent_digitSeries_of_real (linearIndependent_of_unbounded_recurrent_doubling hk hc)

/-- The superpolynomial criterion for the actual complex series evaluations. -/
theorem linearIndependent_digitSeries_of_superpolynomialPrimeWords {k : ℕ} (hk : 2 ≤ k)
    (hc : SuperpolynomialPrimeWords) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] :=
  linearIndependent_digitSeries_of_unbounded_doubling hk
    (unbounded_doubling_of_superpolynomialPrimeWords hc)

/-- Binary normality of the original constant is a sufficient input for full rational
linear independence of the two series values and one. -/
theorem linearIndependent_digitSeries_of_isNormal {k : ℕ} (hk : 2 ≤ k)
    (h : rokickiConstant.IsNormal 2) :
    LinearIndependent ℚ ![(1 : ℂ), digitSeries (1 / 2), digitSeries ((2 ^ k : ℂ)⁻¹)] := by
  apply linearIndependent_digitSeries_of_superpolynomialPrimeWords hk
  intro C e
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).const_mul (C : ℝ)
  simp only [mul_zero] at ht
  obtain ⟨L, hL, hl⟩ := ((eventually_ge_atTop 1).and (ht (gt_mem_nhds zero_lt_one))).exists
  refine ⟨L,hL,?_⟩
  change (C : ℝ) * ((L : ℝ) ^ e / 2 ^ L) < 1 at hl
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hl
  rw [primeBlockComplexity_of_isNormal h L]
  exact_mod_cast hl

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.linearIndependent_digitSeries_of_isNormal
#print axioms RokickiConstant.CrossBase.wordComplexityTransfer_proof
#print axioms RokickiConstant.CrossBase.linearIndependent_of_superpolynomialPrimeWords

#print axioms RokickiConstant.CrossBase.linearIndependent_digitSeries_of_unbounded_recurrent_doubling
