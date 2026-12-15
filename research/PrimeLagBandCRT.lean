/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSlotsTargets

/-! # Independence over a complete set of residues or a complete set of units -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {B : Finset ℕ}

/-- Squarefree period attached to a set of primes. -/
def period (B : Finset ℕ) := ∏ p ∈ B, p

def residues (units : Bool) (P : ℕ) :=
  if units then (range P).filter fun i ↦ Nat.Coprime i P else range P

def classes (units : Bool) (p : ℕ) := Ico (if units then 1 else 0) p

private theorem peel_coprime {p : ℕ} (hp : p.Prime) (h : p ∉ B)
    (hb : ∀ q ∈ B, Nat.Prime q) : p.Coprime (period B) :=
  Nat.coprime_prod_right_iff.mpr fun q hq ↦ (Nat.coprime_primes hp (hb q hq)).mpr
    (fun he ↦ h (he.symm ▸ hq))

theorem period_congr (hb : ∀ p ∈ B, Nat.Prime p) {i j : ℕ}
    (h : ∀ p ∈ B, i ≡ j [MOD p]) : i ≡ j [MOD period B] := by
  induction B using Finset.induction_on with
  | empty => simp [period,Nat.ModEq]; omega
  | @insert p B hp ih =>
    have hu := hb p (mem_insert_self ..)
    have hv (q) (hq : q ∈ B) := hb q (mem_insert_of_mem hq)
    rw [period,prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (peel_coprime hu hp hv)).mp
      ⟨h p (mem_insert_self ..), ih hv (fun q hq ↦ h q (mem_insert_of_mem hq))⟩

theorem period_totient (hb : ∀ p ∈ B, Nat.Prime p) :
    (period B).totient = ∏ p ∈ B, (p-1) := by
  induction B using Finset.induction_on with
  | empty => simp [period]
  | @insert p B hp ih =>
    have hu := hb p (mem_insert_self ..)
    have hv (q) (hq : q ∈ B) := hb q (mem_insert_of_mem hq)
    rw [show period (insert p B) = p * period B from prod_insert hp,prod_insert hp,Nat.totient_mul (peel_coprime hu hp hv),
      Nat.totient_prime hu,ih hv]

theorem residue_count (hb : ∀ p ∈ B, Nat.Prime p) (u : Bool) :
    (residues u (period B)).card = ∏ p : ↥B, (classes u p.val).card := by
  rw [prod_coe_sort (f := fun p ↦ (classes u p).card)]
  cases u with
  | false => simp [residues,classes,period]
  | true =>
    rw [show residues true (period B) = (range (period B)).filter
        (fun i ↦ Nat.Coprime (period B) i) by ext; simp [residues,Nat.coprime_comm],
      ← Nat.totient_eq_card_coprime,period_totient hb]
    simp [classes,Nat.card_Ico]

theorem crt_sum (hb : ∀ p ∈ B, Nat.Prime p) (u : Bool) (f : ↥B → ℕ → ℝ) :
    (∑ i ∈ residues u (period B), ∏ p, f p (i%p.val)) =
      ∏ p, ∑ j ∈ classes u p.val, f p j := by
  let A := residues u (period B)
  let Q (p : ↥B) := classes u p.val
  have hi (i : ↥A) : i.val < period B := by
    have hh := i.property
    cases u <;> simp [A,residues] at hh ⊢ <;> tauto
  have hc (i : ↥A) (p : ↥B) : i.val % p.val ∈ Q p := by
    have hp := hb _ p.property
    have hlt := Nat.mod_lt i.val hp.pos
    apply mem_Ico.mpr
    refine ⟨?_,hlt⟩
    by_cases hu : u = true
    · simp only [hu,if_true]
      have h' := i.property
      simp only [A,residues,hu,if_true,mem_filter] at h'
      have cop := Nat.coprime_prod_right_iff.mp h'.2 p.val p.property
      have hn := hp.coprime_iff_not_dvd.mp cop.symm
      exact Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hn)
    simp [hu]
  let F : ↥A → (∀ p : ↥B, ↥(Q p)) := fun i p ↦ ⟨i.val % p.val,hc i p⟩
  have hf : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨fun i j he ↦ Subtype.ext (Nat.ModEq.eq_of_lt_of_lt
      (period_congr hb fun p hp ↦ ?_) (hi i) (hi j)),?_⟩
    · exact congrArg Subtype.val (congrFun he ⟨p,hp⟩)
    simp only [A,Q,Fintype.card_coe,Fintype.card_pi,residue_count hb]
  let e := Equiv.ofBijective F hf
  let g (p : ↥B) (j : ↥(Q p)) := f p j.val
  rw [← sum_coe_sort]
  exact (e.sum_comp (fun v ↦ ∏ p, g p (v p))).trans ((Fintype.prod_sum g).symm.trans
    (prod_congr rfl fun p _ ↦ sum_coe_sort _ _))

end RokickiConstant.MarkedMoments.Lag.Band
