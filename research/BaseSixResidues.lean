/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Irrational
import research.CrossBaseRelations

/-! # Necessary endpoint residues for dyadic approximations to the base-six prime reading -/

open Real Finset
namespace RokickiConstant.Stammer

/-- The base-six integer formed by the first u prime digits. -/
noncomputable def sixPrefix (u : ℕ) : ℕ :=
  ∑ j ∈ range u, rokickiDigit j * 6^(u-1-j)

/-- The exact identity behind the integer sieve. -/
theorem sixPrefix_add_tail (u : ℕ) :
    (2:ℝ)^u*rokickiConstantBase 6 = (sixPrefix u + expansionTail 6 rokickiDigit u)/(3:ℝ)^u := by
  have h := pow_mul_tsum_sub_expansionTail (b:=6) (by decide)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1<6)) u
  apply (eq_div_iff (by positivity)).2
  rw [mul_right_comm,← mul_pow]
  norm_num at *
  dsimp [sixPrefix,rokickiConstantBase]
  push_cast
  linarith

/-- Every quadratic-quality dyadic fraction forces the base-six prefix residue
to lie near one of the two ends of its residue interval. -/
theorem sixPrefix_residue_endpoints {u : ℕ} (a : ℤ)
    (ha : |rokickiConstantBase 6-a/(2:ℝ)^u| ≤ 1/((2:ℝ)^u)^2) :
    let R := sixPrefix u % 3^u
    2^u*R ≤ 3^u ∨ 2^u*(5*(3^u-R)-1) ≤ 5*3^u := by
  let M := 3^u
  let Q := sixPrefix u / M
  let R := sixPrefix u % M
  have hM : 0<M := by dsimp [M]; positivity
  have hR : R<M := Nat.mod_lt _ hM
  have hsplit : (sixPrefix u:ℝ) = R+(M:ℝ)*Q := by exact_mod_cast (Nat.mod_add_div _ M).symm
  have ht := CrossBase.expansionTail_rokickiDigit_mem_Icc (b:=6) (by decide) u
  have hx := (eq_div_iff (by positivity : (3:ℝ)^u ≠ 0)).mp (sixPrefix_add_tail u)
  have hz : |(sixPrefix u:ℝ)+expansionTail 6 rokickiDigit u-(a:ℝ)*M| ≤ (M:ℝ)/(2:ℝ)^u := by
    have hm : (M:ℝ) = (3:ℝ)^u := by dsimp [M]; push_cast; rfl
    have hid : (sixPrefix u:ℝ)+expansionTail 6 rokickiDigit u-(a:ℝ)*M =
        (rokickiConstantBase 6-a/(2:ℝ)^u)*((2:ℝ)^u*M) := by
      rw [hm,← hx]; field_simp
    rw [hid,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^u*(M:ℝ))]
    apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
    field_simp
  rw [abs_le] at hz
  change 2^u*R ≤ M ∨ 2^u*(5*(M-R)-1) ≤ 5*M
  rcases le_or_gt a (Q:ℤ) with h | h
  · left
    have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (a:ℝ)≤Q) (Nat.cast_nonneg M)
    have hle : (R:ℝ) ≤ M/(2:ℝ)^u := by linarith [hz.2,ht.1]
    exact_mod_cast (show (2:ℝ)^u*R ≤ M by linarith [(le_div_iff₀ (by positivity)).mp hle])
  · right
    have hi : Q+1 ≤ a := by omega
    have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (Q:ℝ)+1≤a) (Nat.cast_nonneg M)
    have he : expansionTail 6 rokickiDigit u ≤ 1/5 := by norm_num at ht; exact ht.2
    have hle : 5*((M:ℝ)-R)-1 ≤ 5*((M:ℝ)/2^u) := by linarith [hz.1]
    have hm : 1≤5*(M-R) := by omega
    have hfin : (2:ℝ)^u*(5*((M:ℝ)-R)-1) ≤ 5*M := by
      rw [← mul_div_assoc] at hle
      linarith [(le_div_iff₀ (by positivity)).mp hle]
    apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hm,
      Nat.cast_sub hR.le, Nat.cast_one] using hfin

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.sixPrefix_residue_endpoints
