/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandLabelTargets

/-! # Encoding the local collision indicators by pins and pairs -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {m : ℕ} {B : Finset ℕ} {e : ℕ → Label m}

theorem period_squarefree (hb : ∀ p ∈ B, Nat.Prime p) : Squarefree (period B) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hb i hi) (hb j hj)).mpr h)
  exact fun p hp ↦ (hb p hp).squarefree

def proper : Label m → Prop
  | none => True
  | some (true,s) => s.Nonempty
  | some (false,s) => 2 ≤ s.card

def pins (i : Fin m) : Label m → Prop
  | some (true,s) => i ∈ s
  | _ => False

def pairs (i j : Fin m) : Label m → Prop
  | some (false,s) => i ∈ s ∧ j ∈ s
  | _ => False

noncomputable def pin (B : Finset ℕ) (e : ℕ → Label m) (i : Fin m) :=
  period (B.filter fun p ↦ pins i (e p))

noncomputable def link (B : Finset ℕ) (e : ℕ → Label m) (i j : Fin m) :=
  period (B.filter fun p ↦ pairs i j (e p))

theorem pin_sf (hb : ∀ p ∈ B, Nat.Prime p) (e : ℕ → Label m) (i : Fin m) :
    Squarefree (pin B e i) :=
  period_squarefree fun p hp ↦ hb p (mem_filter.mp hp).1

theorem link_sf (hb : ∀ p ∈ B, Nat.Prime p) (e : ℕ → Label m) (i j : Fin m) :
    Squarefree (link B e i j) :=
  period_squarefree fun p hp ↦ hb p (mem_filter.mp hp).1

theorem link_symm (B : Finset ℕ) (e : ℕ → Label m) (i j : Fin m) :
    link B e i j = link B e j i := by
  unfold link
  congr 1
  ext p
  simp only [mem_filter]
  cases e p with
  | none => simp [pairs]
  | some x => rcases x with ⟨b,s⟩; cases b <;> simp [pairs,and_comm]

private theorem hit_eq (p : ℕ) (a : Fin m → ℕ) (l : Label m) :
    hit p a l = if proper l ∧ (∀ i, pins i l → a i ≡ 0 [MOD p]) ∧
      (∀ i j, pairs i j l → a i ≡ a j [MOD p]) then 1 else 0 := by
  cases l with
  | none => simp [proper,pins,pairs,hit]
  | some x =>
    rcases x with ⟨b,s⟩
    cases b
    · rw [hit]
      refine if_congr ?_ rfl rfl
      simp only [proper,pins,pairs]
      constructor
      · exact fun h ↦ ⟨h.1,fun _ hf ↦ hf.elim,fun i j hij ↦ h.2 i hij.1 j hij.2⟩
      exact fun h ↦ ⟨h.1,fun i hi j hj ↦ h.2.2 i j ⟨hi,hj⟩⟩
    simp [proper,pins,pairs,hit,Nat.modEq_zero_iff_dvd]

private theorem pin_congr (hb : ∀ p ∈ B, Nat.Prime p) (P : ℕ → Prop) (i j : ℕ) :
    i ≡ j [MOD period (B.filter P)] ↔ ∀ p ∈ B, P p → i ≡ j [MOD p] := by
  constructor
  · intro h p hp hP
    exact h.of_dvd (dvd_prod_of_mem (fun q ↦ q) (mem_filter.mpr ⟨hp,hP⟩))
  intro h
  exact period_congr (fun p hp ↦ hb p (mem_filter.mp hp).1)
    (fun p hp ↦ h p (mem_filter.mp hp).1 (mem_filter.mp hp).2)

theorem event_eq (hb : ∀ p ∈ B, Nat.Prime p) (e : ℕ → Label m) (a : Fin m → ℕ) :
    event B e a = if (∀ p ∈ B, proper (e p)) ∧
      (∀ i, a i ≡ 0 [MOD pin B e i]) ∧ (∀ i j, i < j → a i ≡ a j [MOD link B e i j])
      then 1 else 0 := by
  have hiff : (∀ i j, i < j → a i ≡ a j [MOD link B e i j]) ↔
      (∀ i j, a i ≡ a j [MOD link B e i j]) := by
    refine ⟨fun h i j ↦ ?_,fun h i j _ ↦ h i j⟩
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact h i j h₁
    · subst j; exact Nat.ModEq.refl _
    rw [link_symm]
    exact (h j i h₁).symm
  simp only [event,hit_eq,prod_boole,hiff]
  refine if_congr ?_ rfl rfl
  simp only [pin,link,pin_congr hb]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p hp).1,fun i p hp ↦ (h p hp).2.1 i,
    fun i j p hp ↦ (h p hp).2.2 i j⟩,
    fun h p hp ↦ ⟨h.1 p hp,fun i ↦ h.2.1 i p hp,fun i j ↦ h.2.2 i j p hp⟩⟩

end RokickiConstant.MarkedMoments.Lag.Band
