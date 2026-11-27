/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.Irrational
import RokickiConstant.General.Decoding

/-! # Integer linear relations between the original constant and its sparse-base values -/

open Finset Real

namespace RokickiConstant.CrossBase

/-- Separate the binary power in the coefficient of the sparse-base value. -/
def relation (k v m : ℕ) (A B : ℤ) : Prop :=
  (A : ℝ) + B * rokickiConstant = m * (2 : ℝ) ^ v * rokickiConstantBase (2 ^ k)

/-- Every relation with nonzero binary coefficient has a large sparse-base coefficient
even after removing an arbitrary power of two. -/
def coefficientBound : Prop := ∀ k v m : ℕ, 2 ≤ k → 0 < m → ∀ A B : ℤ, B ≠ 0 →
  relation k v m A B → 2 ^ k - 1 ≤ m

/-- In any relation the dilation exponent divides each period of doubling modulo the odd
part of the sparse coefficient. -/
def periodObstruction : Prop := ∀ k v m : ℕ, 2 ≤ k → 0 < m → Odd m → ∀ A B : ℤ, B ≠ 0 →
  relation k v m A B → ∀ t : ℕ, 0 < t → m ∣ 2 ^ t - 1 → k ∣ t

/-- A run can be shifted to begin at any required residue of the index. -/
private theorem aligned_run {d : ℕ → ℕ} {c : ℕ} (hr : ∀ L, ∃ n, ∀ j < L, d (n + j) = c)
    {M : ℕ} (hM : 0 < M) (w L : ℕ) :
    ∃ i, M ∣ i + w ∧ ∀ j < L, d (i + j) = c := by
  obtain ⟨n, hn⟩ := hr (L + M)
  let r := (n + w) % M
  have hrM : r < M := Nat.mod_lt _ hM
  have ht : r + M * ((n + w) / M) = n + w := Nat.mod_add_div _ _
  refine ⟨n + (M - r), ⟨(n + w) / M + 1, ?_⟩, fun j hj ↦ ?_⟩
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · simpa [Nat.add_assoc] using hn ((M - r) + j) (by omega)

/-- A binary alphabet in base b confines every tail to the interval from zero to 1/(b−1). -/
theorem expansionTail_binary_mem_Icc {b : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ} (hdig : ∀ j, d j ≤ 1)
    (l : ℕ) :
    expansionTail b d l ∈ Set.Icc 0 (1 / ((b : ℝ) - 1)) := by
  have hb₁ : 0 < (b : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < b by omega))
  have hd (n) : (b - 1) * d n < b := by
    have h := hdig n
    interval_cases d n <;> simp <;> omega
  have hu := (expansionTail_mem_Icc hb hd l).2
  have he : expansionTail b (fun n ↦ (b - 1) * d n) l =
      ((b : ℝ) - 1) * expansionTail b d l := by
    rw [expansionTail, expansionTail, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, mul_div_assoc]
  refine ⟨tsum_nonneg (fun _ ↦ by positivity), (le_div_iff₀ hb₁).mpr ?_⟩
  linarith [he]

/-- The odd-prime residue digits satisfy the binary-alphabet sparse-tail bound. -/
theorem expansionTail_rokickiDigit_mem_Icc {b : ℕ} (hb : 2 ≤ b) (l : ℕ) :
    expansionTail b rokickiDigit l ∈ Set.Icc 0 (1 / ((b : ℝ) - 1)) :=
  expansionTail_binary_mem_Icc hb rokickiDigit_le_one l

/-- At aligned indices a relation makes the two shifted tails differ by an integer after
multiplication by the coefficients. The integer is `m P - B N - A 2 ^ i` for the binary prefix
`N` of the original value and the base-`2 ^ k` prefix `P` of the sparse value. -/
theorem exists_mul_binaryTail_sub_mul_expansionTail_eq {k v m i l : ℕ} {A B : ℤ} (hk : 2 ≤ k)
    (hi : i + v = k * l) (h : relation k v m A B) :
    ∃ N P : ℕ, (B : ℝ) * binaryTail rokickiDigit i -
      m * expansionTail (2 ^ k) rokickiDigit l = m * P - B * N - A * 2 ^ i := by
  let b : ℕ := 2 ^ k
  have hb : 2 ≤ b := by exact Nat.le_self_pow (by omega) _
  let P : ℕ := ∑ j ∈ range l, rokickiDigit j * b ^ (l - 1 - j)
  have hp : (b : ℝ) ^ l * rokickiConstantBase b - expansionTail b rokickiDigit l = P := by
    have hh := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (rokickiDigit_le_one j).trans_lt
      (by omega : 1 < b)) l
    simpa [P, rokickiConstantBase] using hh
  have hx := two_pow_mul_rokickiConstant_sub_oeisA362583 i
  change (A : ℝ) + B * rokickiConstant = m * (2 : ℝ) ^ v * rokickiConstantBase b at h
  have hpw : (2 : ℝ) ^ i * 2 ^ v = (b : ℝ) ^ l := by simp [b, ← pow_add, ← pow_mul, hi]
  refine ⟨oeisA362583 i, P, ?_⟩
  change (B : ℝ) * binaryTail rokickiDigit i - m * expansionTail b rokickiDigit l = _
  have hh := congrArg (fun x : ℝ ↦ 2 ^ i * x) h
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at hx
  have hshift : (2 : ℝ) ^ i * (m * 2 ^ v * rokickiConstantBase b) =
      m * ((b : ℝ) ^ l * rokickiConstantBase b) := by rw [← hpw]; ring
  rw [hshift] at hh
  linear_combination hh - (B : ℝ) * hx + (m : ℝ) * hp

/-- A putative relation forces sparse tails to approach the positive integer grid from below
after multiplication by the coefficient. The binary index `i` of the run can be required to
satisfy any congruence `M ∣ i + w` compatible with the alignment `k ∣ i + v`. The integer `a`
is congruent to `A 2 ^ i` modulo `B` and `m`. -/
theorem exists_nat_sub_mul_expansionTail_mem_Ioo {k v m : ℕ} {A B : ℤ} (hk : 2 ≤ k) (hB : B ≠ 0)
    (h : relation k v m A B) (h₀ : ConsecutivePrimesRuns 4 1) (h₁ : ConsecutivePrimesRuns 4 3)
    {ε : ℝ} (hε : 0 < ε) {M w : ℕ} (hM : 0 < M) (hMw : ∀ i, M ∣ i + w → k ∣ i + v) :
    ∃ i l a : ℕ, i + v = k * l ∧ M ∣ i + w ∧ 0 < a ∧
      (∃ N P : ℕ, (a : ℤ) = B * N + A * 2 ^ i - m * P) ∧
      (a : ℝ) - m * expansionTail (2 ^ k) rokickiDigit l ∈ Set.Ioo 0 ε := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (|(B : ℝ)| / ε) (by norm_num : (1 : ℝ) < 2)
  have hband : |(B : ℝ)| * (1 / 2 ^ L) < ε := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hL]
  let c : ℕ := if 0 < B then 1 else 0
  have hr : ∀ M, ∃ n, ∀ j < M, rokickiDigit (n + j) = c := by
    by_cases hpos : 0 < B
    · simpa [c, hpos] using h₁.exists_forall_lt_rokickiDigit_eq (fun _ ↦ rokickiDigit_eq_one_iff)
    · simpa [c, hpos] using h₀.exists_forall_lt_rokickiDigit_eq (fun _ ↦ rokickiDigit_eq_zero_iff)
  obtain ⟨i, hiw, hr⟩ := aligned_run hr hM w L
  obtain ⟨l, hil⟩ := hMw i hiw
  obtain ⟨N, P, hNP⟩ := exists_mul_binaryTail_sub_mul_expansionTail_eq hk hil h
  let z : ℤ := m * P - B * N - A * 2 ^ i
  have hz : (B : ℝ) * binaryTail rokickiDigit i - m * expansionTail (2 ^ k) rokickiDigit l = z := by
    rw [hNP]; push_cast [z]; ring
  let x := binaryTail rokickiDigit i
  let y := expansionTail (2 ^ k) rokickiDigit l
  change (B : ℝ) * x - m * y = z at hz
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := binaryTail_rokickiDigit_mem_Ioo _
  have hy : 0 ≤ (m : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  suffices ∃ a : ℤ, (∃ N P : ℕ, a = B * N + A * 2 ^ i - m * P) ∧ (a : ℝ) - m * y ∈ Set.Ioo 0 ε by
    obtain ⟨a, hNP, ha, ha'⟩ := this
    have hpos : (0 : ℤ) < a := by exact_mod_cast (show (0 : ℝ) < a by linarith)
    refine ⟨i, l, a.toNat, hil, hiw, by omega, by rwa [Int.toNat_of_nonneg hpos.le], ?_⟩
    exact_mod_cast (show ((a.toNat : ℤ) : ℝ) - m * y ∈ Set.Ioo 0 ε by
      simpa [hpos.le] using And.intro ha ha')
  by_cases hpos : 0 < B
  · have hb : (0 : ℝ) < B := by exact_mod_cast hpos
    have hr' := one_sub_one_div_two_pow_le_binaryTail rokickiDigit_le_one
      (by simpa [c, hpos] using hr : ∀ j < L, rokickiDigit (i + j) = 1)
    rw [abs_of_pos hb] at hband
    have hh : (B : ℝ) * (1 - x) < ε :=
      (mul_le_mul_of_nonneg_left (by change 1 - binaryTail _ _ ≤ _; linarith) hb.le).trans_lt hband
    refine ⟨B - z, ⟨N + 1, P, by push_cast [z]; ring⟩, ?_⟩
    rw [Int.cast_sub]
    exact ⟨by linarith [mul_pos hb (sub_pos.mpr hx.2)], by linarith⟩
  · have hb : (B : ℝ) < 0 := by exact_mod_cast (show B < 0 by omega)
    have hr' := binaryTail_le_one_div_two_pow rokickiDigit_le_one
      (by simpa [c, hpos] using hr : ∀ j < L, rokickiDigit (i + j) = 0)
    rw [abs_of_neg hb] at hband
    have hh : -(B : ℝ) * x < ε :=
      (mul_le_mul_of_nonneg_left hr' (neg_nonneg.mpr hb.le)).trans_lt hband
    refine ⟨-z, ⟨N, P, by push_cast [z]; ring⟩, ?_⟩
    rw [Int.cast_neg]
    exact ⟨by linarith [mul_neg_of_neg_of_pos hb hx.1], by linarith⟩

/-- The base-b prefix between two aligned sparse tails is an ordinary integer. -/
theorem exists_pow_mul_expansionTail_eq_add {b : ℕ} (hb : 2 ≤ b) (l j : ℕ) :
    ∃ P : ℕ, (b : ℝ) ^ j * expansionTail b rokickiDigit l =
      P + expansionTail b rokickiDigit (l + j) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨b * P + rokickiDigit (l + j), ?_⟩
    rw [show l + (j + 1) = l + j + 1 by omega,
      expansionTail_succ hb (fun n ↦ (rokickiDigit_le_one n).trans_lt hb) _, pow_succ]
    push_cast
    linear_combination (b : ℝ) * hP

/-- One nonzero numerator survives all low-digit restrictions imposed by the sparse base. -/
def gridObstruction : Prop := ∀ k v m : ℕ, 2 ≤ k → 0 < m → ∀ A B : ℤ, B ≠ 0 →
  relation k v m A B → ∃ a : ℕ, 0 < a ∧ a < m ∧
    ∀ j : ℕ, ((2 ^ k) ^ j * a % m) * (2 ^ k - 1) ≤ m

/-- If a sparse tail is sufficiently close to the grid then the next J remainders all lie in
the permissible subinterval. The finite integer margin is one unit after multiplication by b−1. -/
private theorem grid_prefix {b m J l a : ℕ} (hb : 3 ≤ b) (hm : 0 < m)
    (h : (a : ℝ) - m * expansionTail b rokickiDigit l ∈
      Set.Ioo 0 (1 / ((b : ℝ) ^ J * (b - 1)))) {j : ℕ} (hj : j ≤ J) :
    (b ^ j * a % m) * (b - 1) ≤ m ∧ (j = 0 → a < m) := by
  obtain ⟨P, hP⟩ := exists_pow_mul_expansionTail_eq_add (by omega : 2 ≤ b) l j
  let y := expansionTail b rokickiDigit (l + j)
  let e := (a : ℝ) - m * expansionTail b rokickiDigit l
  let r : ℤ := (b : ℤ) ^ j * a - m * P
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have he : (b : ℝ) ^ j * e * (b - 1) < 1 := by
    have hupper := (lt_div_iff₀ (by positivity : 0 < (b : ℝ) ^ J * (b - 1))).mp h.2
    have hp : (b : ℝ) ^ j ≤ (b : ℝ) ^ J := pow_le_pow_right₀ hb'.le hj
    have := mul_le_mul_of_nonneg_right hp (mul_nonneg h.1.le (sub_nonneg.mpr hb'.le))
    dsimp only [e]
    linarith
  have hy := expansionTail_rokickiDigit_mem_Icc (by omega : 2 ≤ b) (l + j)
  have hry : (r : ℝ) = (b : ℝ) ^ j * e + m * y := by
    dsimp [r, e, y]
    push_cast
    linear_combination (m : ℝ) * hP
  have hpos : 0 < (r : ℝ) := by
    rw [hry]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) h.1) (mul_nonneg (by positivity) hy.1)
  have htop : (r : ℝ) * (b - 1) < (m : ℝ) + 1 := by
    have hy' := (le_div_iff₀ (sub_pos.mpr hb')).mp hy.2
    have hh := mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg m)
    rw [hry]
    dsimp only [y] at *
    linarith
  have hr₀ : 0 < r := by exact_mod_cast hpos
  have hr : r * (b - 1 : ℤ) ≤ m := by
    have hh : r * (b - 1 : ℤ) < m + 1 := by exact_mod_cast htop
    omega
  have hnat : r.toNat * (b - 1) ≤ m := by
    have heq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr₀.le
    exact_mod_cast (show (r.toNat : ℤ) * ((b - 1 : ℕ) : ℤ) ≤ m by
      rw [heq, Nat.cast_sub (by omega : 1 ≤ b)]; exact hr)
  have hlt : r.toNat < m := by
    have htwo : 2 ≤ b - 1 := by omega
    have := Nat.mul_le_mul_left r.toNat htwo
    omega
  have hsplit : b ^ j * a = r.toNat + m * P := by
    exact_mod_cast (show (b : ℤ) ^ j * a = (r.toNat : ℤ) + m * P by
      rw [Int.toNat_of_nonneg hr₀.le]; dsimp [r]; ring)
  constructor
  · rwa [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rintro rfl
    have hzero : P = 0 := by
      simp only [pow_zero, one_mul, add_zero] at hP
      exact_mod_cast (show (P : ℝ) = 0 by linarith)
    simpa [hzero] using hsplit.trans_lt (by simpa [hzero] using hlt)

/-- Every actual relation has a positive rational grid point in the base-b missing-digit set. -/
theorem gridObstruction_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : gridObstruction := by
  classical
  intro k v m hk hm A B hB hrel
  let b : ℕ := 2 ^ k
  have hb : 3 ≤ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    change 3 ≤ 2 ^ k
    omega
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  by_contra! hfail
  have hf (a : Fin m) : ∃ j : ℕ, 0 < a.val → m < (b ^ j * a.val % m) * (b - 1) := by
    by_cases ha : 0 < a.val
    · obtain ⟨j, hj⟩ := hfail a.val ha a.isLt
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨0, fun hh ↦ (ha hh).elim⟩
  choose j hj using hf
  let J := Finset.univ.sup j
  obtain ⟨-, l, a, -, -, ha, -, he⟩ := exists_nat_sub_mul_expansionTail_mem_Ioo hk hB hrel h₀ h₁
    (show (0 : ℝ) < 1 / ((b : ℝ) ^ J * (b - 1)) by positivity) (by omega : 0 < k) fun _ h ↦ h
  have ham := (grid_prefix hb hm he (Nat.zero_le _)).2 rfl
  let i : Fin m := ⟨a, ham⟩
  exact (hj i ha).not_ge (grid_prefix hb hm he (Finset.le_sup (Finset.mem_univ i) : j i ≤ J)).1

/-- The orbit in the permitted interval forces the sparse spacing to divide every doubling
period. A nonzero remainder of the period would contract a positive integer orbit. -/
theorem periodObstruction_of_grid (hgrid : gridObstruction) : periodObstruction := by
  classical
  intro k v m hk hm hodd A B hB hrel t ht hd
  obtain ⟨a, ha, ham, hlow⟩ := hgrid k v m hk hm A B hB hrel
  let b : ℕ := 2 ^ k
  let r (j : ℕ) := b ^ j * a % m
  have hr (j : ℕ) : 0 < r j := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hdvd := Nat.dvd_of_mod_eq_zero (show b ^ j * a % m = 0 from hzero)
    have hcop : (b ^ j).Coprime m := ((Nat.coprime_two_left.mpr hodd).pow_left k).pow_left j
    exact (not_le_of_gt ham) (Nat.le_of_dvd ha (hcop.symm.dvd_of_dvd_mul_left hdvd))
  let q := t / k
  let s := t % k
  have hst : s + k * q = t := Nat.mod_add_div _ _
  have hs : s < k := Nat.mod_lt _ (by omega)
  by_contra hbad
  have hs₀ : 0 < s := Nat.pos_of_ne_zero fun hz ↦ hbad (Nat.dvd_of_mod_eq_zero hz)
  have hs₂ : 2 ≤ 2 ^ s := Nat.le_self_pow hs₀.ne' _
  have hpow : 2 ^ s < b - 1 := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show s + 1 ≤ k by omega)
    rw [pow_succ] at hh
    change 2 ^ s < 2 ^ k - 1
    omega
  have hmEq : 2 ^ t ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow t 2 (by decide))).2 hd).symm
  have hdesc (j : ℕ) : r (j + q) < r j := by
    have hlo := hlow (j + q)
    change r (j + q) * (b - 1) ≤ m at hlo
    have hsmall : 2 ^ s * r (j + q) < m := by
      rw [mul_comm]
      exact (Nat.mul_lt_mul_of_pos_left hpow (hr _)).trans_le hlo
    have hEq : 2 ^ s * r (j + q) ≡ r j [MOD m] := calc
      _ ≡ 2 ^ s * (b ^ (j + q) * a) [MOD m] := (Nat.mod_modEq _ _).mul_left _
      _ = 2 ^ t * (b ^ j * a) := by
        rw [← hst, pow_add 2, pow_mul, pow_add]; dsimp only [b]; ring
      _ ≡ 1 * (b ^ j * a) [MOD m] := hmEq.mul_right _
      _ ≡ r j [MOD m] := by simpa only [one_mul] using (Nat.mod_modEq _ _).symm
    have he := hEq.eq_of_lt_of_lt hsmall (Nat.mod_lt _ hm)
    have := Nat.mul_le_mul_right (r (j + q)) hs₂
    have := hr (j + q)
    omega
  have hne : ∃ n, ∃ j, r j = n := ⟨r 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hne
  have hmin := Nat.find_min' hne (show ∃ i, r i = r (j + q) from ⟨_, rfl⟩)
  have := hdesc j
  omega

/-- Both constant prime-residue runs imply the size bound for relations between the two values. -/
theorem coefficientBound_of_runs (h₀ : ConsecutivePrimesRuns 4 1)
    (h₁ : ConsecutivePrimesRuns 4 3) : coefficientBound := by
  intro k v m hk hm A B hB hrel
  obtain ⟨a, ha, ham, horbit⟩ := gridObstruction_of_runs h₀ h₁ k v m hk hm A B hB hrel
  have hh := horbit 0
  simp only [pow_zero, one_mul, Nat.mod_eq_of_lt ham] at hh
  exact (Nat.le_mul_of_pos_left _ ha).trans hh

/-- Already at the first iterate, odd part five is impossible in base four. -/
theorem not_relation_four_five (hgrid : gridObstruction) (v : ℕ) (A B : ℤ) (hB : B ≠ 0) :
    ¬relation 2 v 5 A B := by
  intro h
  obtain ⟨a, ha, ham, horbit⟩ := hgrid 2 v 5 (by decide) (by decide) A B hB h
  have h₀ := horbit 0
  simp only [pow_zero, one_mul, Nat.mod_eq_of_lt ham] at h₀
  have he : a = 1 := by norm_num at h₀; omega
  subst a
  have hh := horbit 1
  norm_num at hh

/-- For even spacing an odd prime-power coefficient can only occur at base four,
and its prime must be three. -/
def primePowerObstruction : Prop := ∀ k v p e : ℕ, 2 ≤ k → Even k → p.Prime → Odd p → 0 < e →
  ∀ A B : ℤ, B ≠ 0 → relation k v (p ^ e) A B → k = 2 ∧ p = 3

/-- If a power of two acts as minus one on the grid, the reflected numerator and a shifted
numerator must together reach the modulus. The sparse interval permits this only at base four. -/
private theorem reflection {k m a t : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (ha : 0 < a) (ham : a < m)
    (hgood : ∀ j : ℕ, ((2 ^ k) ^ j * a % m) * (2 ^ k - 1) ≤ m)
    (hneg : m ∣ 2 ^ t + 1) : k = 2 ∧ 3 ∣ m := by
  let b : ℕ := 2 ^ k
  let s := t % k
  let q := t / k
  let r := b ^ q * a % m
  have ht : s + k * q = t := Nat.mod_add_div _ _
  have hs : s < k := Nat.mod_lt _ (by omega)
  have hscale : 2 ^ s * b ^ q = 2 ^ t := by rw [← ht, pow_add, pow_mul]
  have hEq : a + 2 ^ s * r ≡ 0 [MOD m] := calc
    _ ≡ a + 2 ^ s * (b ^ q * a) [MOD m] :=
      ((Nat.mod_modEq _ _).mul_left _).add_left _
    _ = (2 ^ t + 1) * a := by rw [← hscale]; ring
    _ ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hneg _)
  have hsum : m ≤ a + 2 ^ s * r :=
    Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp hEq)
  have h₀ := hgood 0
  simp only [pow_zero, one_mul, Nat.mod_eq_of_lt ham] at h₀
  change a * (b - 1) ≤ m at h₀
  have hr : r * (b - 1) ≤ m := hgood q
  have hmax : b - 1 ≤ 1 + 2 ^ s := by
    apply (Nat.le_of_mul_le_mul_right ?_ hm)
    calc
      (b - 1) * m ≤ (b - 1) * (a + 2 ^ s * r) := Nat.mul_le_mul_left _ hsum
      _ = a * (b - 1) + 2 ^ s * (r * (b - 1)) := by ring
      _ ≤ m + 2 ^ s * m := Nat.add_le_add h₀ (Nat.mul_le_mul_left _ hr)
      _ = (1 + 2 ^ s) * m := by ring
  have hpow : 2 ^ s * 2 ≤ b := by
    simpa only [pow_succ] using Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ k by omega)
  have hk' : k = 2 := by
    by_contra! hh
    have hbig : 8 ≤ b :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega)
    omega
  refine ⟨hk', ?_⟩
  have hb : b = 4 := by simp [b, hk']
  have hs' : 2 ^ s ≤ 2 := by omega
  have := Nat.mul_le_mul_right r hs'
  rw [hb] at h₀ hr
  exact ⟨a, by omega⟩

/-- An even minimal doubling period modulo an odd prime power contains minus one at its
half-period. -/
private theorem exists_dvd_two_pow_add_one {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hperiod : ∀ t : ℕ, 0 < t → p^e ∣ 2^t - 1 → Even t) : ∃ t : ℕ, p^e ∣ 2^t + 1 := by
  classical
  let m := p^e
  have hm : 0 < m := pow_pos hp.pos _
  have hcop : (2 : ℕ).Coprime m := (Nat.coprime_two_left.mpr hodd).pow_right e
  have hne : ∃ t : ℕ, 0 < t ∧ m ∣ 2^t - 1 := by
    refine ⟨m.totient, Nat.totient_pos.mpr hm, ?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
      (Nat.ModEq.pow_totient hcop).symm
  let T := Nat.find hne
  have hT : 0 < T ∧ m ∣ 2^T - 1 := Nat.find_spec hne
  obtain ⟨t, ht⟩ := hperiod T hT.1 hT.2
  have htpos : 0 < t := by omega
  let x := 2^t
  have hx : 1 ≤ x := Nat.one_le_pow _ 2 (by decide)
  have heq : 2^T - 1 = (x-1)*(x+1) := by
    rw [ht, pow_add]
    change x*x-1 = (x-1)*(x+1)
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hx
    rw [hu]
    simp only [Nat.add_sub_cancel_left]
    have h : (1 + u) * (1 + u) = 1 + u * (1 + u + 1) := by ring
    rw [h, Nat.add_sub_cancel_left]
  have hprod : m ∣ (x-1)*(x+1) := heq ▸ hT.2
  have hnot : ¬m ∣ x-1 := fun hd ↦ by
    have := Nat.find_min' hne (And.intro htpos hd)
    change T ≤ t at this
    omega
  have hplus : p ∣ x+1 := by
    by_contra hbad
    have hc : m.Coprime (x+1) := (hp.coprime_iff_not_dvd.mpr hbad).pow_left e
    exact hnot (hc.dvd_of_dvd_mul_right hprod)
  have hminus : ¬p ∣ x-1 := by
    intro hh
    have hd := Nat.dvd_sub hplus hh
    have : x+1-(x-1) = 2 := by omega
    rw [this] at hd
    have hp2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hp₁ := hp.two_le
    obtain ⟨u, hu⟩ := hodd
    omega
  exact ⟨t, ((hp.coprime_iff_not_dvd.mpr hminus).pow_left e).dvd_of_dvd_mul_left hprod⟩

/-- The grid and period obstructions rule out all prime powers except powers of three
in the base-four case, for every even spacing. -/
theorem primePowerObstruction_of_grid (hgrid : gridObstruction) : primePowerObstruction := by
  intro k v p e hk heven hp hodd _ A B hB hrel
  have hm := pow_pos hp.pos e
  have hord := periodObstruction_of_grid hgrid k v (p^e) hk hm (hodd.pow) A B hB hrel
  obtain ⟨t, ht⟩ := exists_dvd_two_pow_add_one hp hodd fun t ht hd ↦ by
    obtain ⟨j, hj⟩ := hord t ht hd
    obtain ⟨u, hu⟩ := heven
    exact ⟨u * j, by rw [hj, hu, Nat.add_mul]⟩
  obtain ⟨a, ha, ham, hg⟩ := hgrid _ _ _ hk hm _ _ hB hrel
  obtain ⟨hk', hd⟩ := reflection hk hm ha ham hg ht
  have hp' : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hd)
  exact ⟨hk', hp'.symm⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.coefficientBound_of_runs

#print axioms RokickiConstant.CrossBase.gridObstruction_of_runs
#print axioms RokickiConstant.CrossBase.periodObstruction_of_grid

#print axioms RokickiConstant.CrossBase.primePowerObstruction_of_grid
