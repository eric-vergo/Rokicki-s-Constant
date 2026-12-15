/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothModelTargets
import research.SmoothBins
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Power-spaced binary digits realize double logarithm growth -/

open Finset Real
namespace RokickiConstant.MixedPower

private def height (m n : ℕ) : ℕ := 2^(m^n)
private noncomputable def partialValue (m n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), 1 / (2:ℝ)^(m^j)

private theorem height_succ (m n : ℕ) : height m (n+1) = height m n ^ m := by
  simp only [height, pow_succ m, pow_mul]

private theorem height_two {m : ℕ} (hm : 4 ≤ m) (n : ℕ) : 2 ≤ height m n :=
  one_lt_pow₀ (by decide : 1 < (2:ℕ)) (pow_ne_zero n (by omega : m ≠ 0))

private theorem height_strict {m : ℕ} (hm : 4 ≤ m) : StrictMono (height m) :=
  fun _ _ hn ↦ Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by omega) hn)

private theorem partial_succ (m n : ℕ) :
    partialValue m (n+1) = partialValue m n + 1 / height m (n+1) := by
  unfold partialValue height
  rw [sum_range_succ]
  push_cast
  rfl

private theorem partial_fraction {m : ℕ} (hm : 4 ≤ m) (n : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a < height m n ∧ Odd a ∧ partialValue m n = a / (height m n : ℝ) := by
  induction n with
  | zero => exact ⟨1, by simp [height, partialValue]⟩
  | succ n ih =>
    obtain ⟨a,ha,hlt,ho,he⟩ := ih
    let r := m^(n+1) - m^n
    have hr : 0 < r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
    have hd : height m (n+1) = height m n * 2^r := by
      unfold height
      unfold r
      rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega : 0 < m)
        (Nat.le_succ n))]
    have ht : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
    refine ⟨a * 2^r + 1, by omega, ?_, ?_, ?_⟩
    · rw [hd]
      have h := Nat.mul_le_mul_right (2^r) (show a+1 ≤ height m n from hlt)
      rw [add_mul, one_mul] at h
      omega
    · obtain ⟨k,hk⟩ := dvd_pow_self 2 hr.ne'
      exact ⟨a*k, by rw [hk]; ring⟩
    · rw [partial_succ, he, hd]
      have hp : (0:ℝ) < height m n := by exact_mod_cast ha.trans hlt
      push_cast
      field_simp

private theorem partial_bound {m : ℕ} (hm : 4 ≤ m) (n : ℕ) :
    partialValue m n ≤ sparseValue m ∧
      sparseValue m ≤ partialValue m n + 2/(height m (n+1):ℝ) := by
  have hlo : Monotone (partialValue m) := monotone_nat_of_le_succ fun i ↦ by
    rw [partial_succ]
    exact le_add_of_nonneg_right (by positivity)
  have hhi : Antitone (fun i ↦ partialValue m i + 2/(height m (i+1):ℝ)) :=
    antitone_nat_of_succ_le fun i ↦ by
      have h : (2:ℝ) ≤ height m (i+1) := by exact_mod_cast height_two hm (i+1)
      have hd : 2 * (height m (i+1):ℝ) ≤ height m (i+1+1) := by
        rw [height_succ m (i+1), Nat.cast_pow]
        exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
          ((sq _).symm.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) hd
      rw [partial_succ m i]
      rw [show (2:ℝ)/(2*height m (i+1)) = 1/height m (i+1) by ring] at ht
      rw [show (2:ℝ)/height m (i+1) = 1/height m (i+1) + 1/height m (i+1) by ring]
      linarith only [ht]
  have hu : ∀ i, partialValue m i ≤ partialValue m n + 2/(height m (n+1):ℝ) := by
    intro i
    rcases le_total i n with h|h
    · exact (hlo h).trans (le_add_of_nonneg_right (by positivity))
    · exact le_trans (le_add_of_nonneg_right (by positivity)) (hhi h)
  change partialValue m n ≤ (⨆ i, partialValue m i) ∧ _
  exact ⟨le_ciSup ⟨_,Set.forall_mem_range.mpr hu⟩ n, ciSup_le hu⟩


private theorem partial_error {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : η + 3 ≤ m)
    (n : ℕ) : |sparseValue m - partialValue m n| * (height m n:ℝ)^2 ≤
      1 / (height m n:ℝ)^η := by
  have hm' : 4 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast (show (3:ℝ) < m by linarith))
  have hd : (2:ℝ) ≤ height m n := by exact_mod_cast height_two hm' n
  have hp : (1:ℝ) < height m n := by linarith
  obtain ⟨hl,hu⟩ := partial_bound hm' n
  rw [height_succ, Nat.cast_pow] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hu) (sq_nonneg _)).trans ?_
  have hpow : (height m n:ℝ)^η * (height m n:ℝ)^3 ≤ (height m n:ℝ)^m := by
    rw [← rpow_natCast _ 3, ← rpow_add (by positivity), ← rpow_natCast _ m]
    exact rpow_le_rpow_of_exponent_le hp.le (by norm_num; exact hm)
  have ht := (mul_le_mul_of_nonneg_left hd (show 0 ≤
    (height m n:ℝ)^η * (height m n:ℝ)^2 by positivity))
  field_simp
  linarith only [ht,hpow]

private theorem primitive_prefix {m : ℕ} (hm : 4 ≤ m) (n : ℕ) :
    ∃ a : ℕ, primitivePair a (height m n) ∧ partialValue m n = a / (height m n : ℝ) := by
  obtain ⟨a,ha,hD,ho,he⟩ := partial_fraction hm n
  exact ⟨a,⟨ha,hD.le,(Nat.coprime_pow_right_iff (by positivity : 0 < m^n) a 2).mpr
    ho.coprime_two_right⟩,he⟩

private theorem sparse_irrational {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : η + 3 ≤ m) :
    Irrational (sparseValue m) := by
  rintro ⟨q,hq⟩
  have hm' : 4 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast (show (3:ℝ) < m by linarith))
  let n := q.den + 1
  obtain ⟨a,ha,he⟩ := primitive_prefix hm' n
  let D := height m n
  let z : ℚ := (a:ℤ) / (D:ℤ)
  have hd : (1:ℝ) < D := by exact_mod_cast height_two hm' n
  have hz : z.den = D := by
    have hd' : (0:ℤ) < D := by exact_mod_cast (ha.1.trans_le ha.2.1)
    apply Int.ofNat_inj.mp
    exact Rat.den_div_eq_of_coprime (a := a) hd' (by simpa using ha.2.2)
  have hv : (z:ℝ) = partialValue m n := by rw [he]; simp [z,D]
  have hb : |(q:ℝ) - z| < 1/(z.den:ℝ)^2 := by
    rw [hq,hv,hz,lt_div_iff₀ (by positivity)]
    exact (partial_error hη hm n).trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_lt_rpow hd hη))
  have hrat : |q - z| < 1/(z.den:ℚ)^2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hb
  have hle := (Rat.den_le_and_le_num_le_of_sub_lt_one_div_den_sq hrat).1
  rw [hz] at hle
  exact (Nat.not_succ_le_self q.den) (((height_strict hm').id_le n).trans hle)

theorem smoothModelLaw_proof : smoothModelLaw := by
  intro η hη m hm
  refine ⟨sparse_irrational hη hm, ?_⟩
  have hm' : 4 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast (show (3:ℝ) < m by linarith))
  choose a ha he using primitive_prefix hm'
  intro n
  let f (i : ℕ) := (a i,height m i)
  have hf : Function.Injective f := fun _ _ h ↦ (height_strict hm').injective (congrArg Prod.snd h)
  refine ⟨(range (n+1)).image f, by rw [card_image_of_injective _ hf,card_range],?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  refine ⟨ha i,(height_strict hm').monotone (Nat.le_of_lt_succ (mem_range.mp hi)),?_⟩
  intro S
  have hd : (0:ℝ) < height m i := by exact_mod_cast (ha i).1.trans_le (ha i).2.1
  have hu : (1:ℝ) ≤ (smoothPart S (a i):ℝ) * smoothPart S (height m i) := by
    exact_mod_cast Nat.mul_pos (smoothPart_pos S _) (smoothPart_pos S _)
  refine (div_le_self (by positivity) hu).trans ?_
  have h := partial_error hη hm i
  rw [he, sub_div' hd.ne', abs_div, abs_of_pos hd, mul_comm (sparseValue m)] at h
  dsimp [f]
  field_simp at h ⊢
  exact h

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothModelLaw_proof
