/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ResidueRuns

/-! # Terminal gaps of long congruent prime strings -/

namespace RokickiConstant.GapCarry

/-- Every prime in the indicated block is one modulo 2^L, and its next prime
leaves that residue. -/
def runExit (n L : ℕ) : Prop :=
  (∀ j ≤ L, Nat.nth Nat.Prime (n+j) ≡ 1 [MOD 2^L]) ∧
    ¬ Nat.nth Nat.Prime (n+L+1) ≡ 1 [MOD 2^L]

private theorem late_class {m : ℕ} (h : ShiuHypothesis m) {a : ℕ}
    (ha : a.Coprime m) (N H : ℕ) :
    ∃ n, N ≤ n ∧ ∀ j < H, Nat.nth Nat.Prime (n+j) ≡ a [MOD m] := by
  obtain ⟨s,hs⟩ := h a ha (N+H)
  exact ⟨s+N, by omega, fun j hj ↦ by simpa [Nat.add_assoc] using hs (N+j) (by omega)⟩

/-- A congruent string followed anywhere by a prime outside its class
contains a right exit before that prime. -/
theorem exists_runExit_between {s t L : ℕ} (ht : s+L+1 ≤ t)
    (hblock : ∀ j < L+1, Nat.nth Nat.Prime (s+j) ≡ 1 [MOD 2^L])
    (hd : ¬ Nat.nth Nat.Prime t ≡ 1 [MOD 2^L]) :
    ∃ n, s ≤ n ∧ n+L < t ∧ runExit n L := by
  have hex : ∃ j, ¬ Nat.nth Nat.Prime (s+L+1+j) ≡ 1 [MOD 2^L] :=
    ⟨t-(s+L+1),by rwa [Nat.add_sub_of_le ht]⟩
  classical
  let u := Nat.find hex
  refine ⟨s+u,by omega,?_,?_,?_⟩
  · have hmin := Nat.find_min' hex (show ¬ Nat.nth Nat.Prime (s+L+1+(t-(s+L+1))) ≡ 1 [MOD 2^L] by rwa [Nat.add_sub_of_le ht])
    change Nat.find hex ≤ _ at hmin
    dsimp [u]
    omega
  · intro j hj
    by_cases hb : u+j ≤ L
    · simpa [Nat.add_assoc] using hblock (u+j) (by omega)
    · have hh : u+j-(L+1) < u := by omega
      have hv := Nat.find_min hex hh
      simp only [not_not] at hv
      convert hv using 2
      omega
  · rw [show s+u+L+1 = s+L+1+Nat.find hex by dsimp [u]; omega]
    exact Nat.find_spec hex

/-- Shiu supplies genuine exits arbitrarily far out, so the remaining
constraint concerns the gaps *after* the residue string ends. -/
theorem exists_late_runExit (L : ℕ) (hL : 2 ≤ L) (h : ShiuHypothesis (2^L)) (N : ℕ) :
    ∃ n, N ≤ n ∧ runExit n L := by
  let m := 2^L
  have hm : 4 ≤ m := show 2^2 ≤ 2^L from Nat.pow_le_pow_right (by decide) hL
  obtain ⟨s,hs,hblock⟩ := late_class h (a := 1) (by simp) N (L+1)
  have hc : (m-1).Coprime m := by
    have he : m = m-1+1 := by omega
    exact he ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨t,ht,hother⟩ := late_class h hc (s+L+1) 1
  have hd : ¬ Nat.nth Nat.Prime t ≡ 1 [MOD m] := by
    intro hp
    have he := ((by simpa using hother 0 (by decide) : Nat.nth Nat.Prime t ≡ m-1 [MOD m]).symm.trans hp)
    change (m-1)%m = 1%m at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  obtain ⟨n,hn,_,he⟩ := exists_runExit_between ht hblock hd
  exact ⟨n,hs.trans hn,he⟩

/-- The last L gaps through a congruence exit satisfy the triangular
divisibility condition of the general modular criterion. -/
theorem runExit_dvd {n L : ℕ} (h : runExit n L) (j : ℕ) (hj : j < L) :
    2^(j+1) ∣ Nat.nth Nat.Prime (n+j+1)-Nat.nth Nat.Prime (n+j) := by
  have hg := (h.1 j hj.le).trans (h.1 (j+1) (by omega)).symm
  have hp := (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (n+j))).le
  exact (pow_dvd_pow 2 hj).trans ((Nat.modEq_iff_dvd' hp).mp hg)

end RokickiConstant.GapCarry
