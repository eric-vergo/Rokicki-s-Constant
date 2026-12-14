/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SkipPairLower

/-! # Controlling the increase in equal pairs when skips are allowed -/

open Finset

namespace RokickiConstant.GapWords

private theorem graph_bound {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset ℕ) (f : ℕ → α) (R : α → α → Prop) [DecidableRel R]
    (hs : ∀ a b, R a b → R b a) (D : ℕ)
    (hd : ∀ a, (univ.filter (R a)).card ≤ D) :
    pairCount S (fun m n ↦ R (f m) (f n)) ≤ D * pairCount S (fun m n ↦ f m = f n) := by
  let C (a : α) := ((S.filter fun m ↦ f m = a).card : ℝ)
  have hc (F : α → ℝ) : ∑ m ∈ S, F (f m) = ∑ a, C a * F a := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ ↦ mem_univ _)]
    apply sum_congr rfl
    intro a _
    rw [show C a * F a = ∑ _m ∈ S.filter (fun m ↦ f m = a), F a by simp [C]]
    exact sum_congr rfl fun m hm ↦ congrArg F (mem_filter.mp hm).2
  have he : pairCount S (fun m n ↦ f m = f n) = ∑ a, C a ^ 2 := by
    simp_rw [sq]
    rw [← hc C]
    apply sum_congr rfl
    intro m _
    unfold C
    congr 2
    ext n
    simp [eq_comm]
  have hp : pairCount S (fun m n ↦ R (f m) (f n)) =
      ∑ a, ∑ b, if R a b then C a * C b else 0 := by
    have h (a : α) : ((S.filter fun n ↦ R a (f n)).card : ℝ) =
        ∑ b, if R a b then C b else 0 := by
      simpa [← sum_filter] using hc (fun b ↦ if R a b then 1 else 0)
    unfold pairCount
    simp_rw [h]
    rw [hc (fun a ↦ ∑ b, if R a b then C b else 0)]
    simp [mul_sum]
  have hu : (∑ a, ∑ b, if R a b then C a ^ 2 else 0) ≤ D * ∑ a, C a ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd a)) (sq_nonneg _)
  have hv : (∑ a, ∑ b, if R a b then C b ^ 2 else 0) ≤ D * ∑ a, C a ^ 2 := by
    rw [sum_comm]
    exact le_trans (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
      by simp only [show R b a ↔ R a b from ⟨hs _ _, hs _ _⟩]; exact le_rfl) hu
  rw [hp, he]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul ((D : ℝ) * _), mul_sum]
  refine le_trans ?_ (add_le_add hu hv)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  split <;> nlinarith [sq_nonneg (C a - C b)]

private theorem embedding_card_le (r s : ℕ) :
    Fintype.card (Fin r ↪o Fin (r + s)) ≤ Nat.choose (r + s) s := by
  classical
  let A (f : Fin r ↪o Fin (r + s)) := univ.image f
  have hc (f) : (A f).card = r := by simp [A, card_image_of_injective _ f.injective]
  have h : (univ : Finset (Fin r ↪o Fin (r + s))).card ≤
      (univ.powersetCard r : Finset (Finset (Fin (r + s)))).card := by
    apply card_le_card_of_injOn A
    · exact fun f _ ↦ mem_powersetCard.mpr ⟨subset_univ _, hc f⟩
    intro f _ g _ he
    have he : A f = A g := he
    exact (orderEmbOfFin_unique' (hc f) (fun i ↦ mem_image_of_mem _ (mem_univ i))).trans
      (orderEmbOfFin_unique' (hc f) (fun i ↦ he.symm ▸ mem_image_of_mem g (mem_univ i))).symm
  rw [← Nat.choose_symm_add]
  simpa [card_powersetCard] using h

private abbrev Input (k : ℕ) := Bit × Word k

private def project {r k : ℕ} (f : Fin r ↪o Fin k) (a : Input k) : Input r :=
  (a.1, a.2 ∘ f)

private theorem fiber_le {r s : ℕ} (g : Fin r ↪o Fin (r + s)) (a : Input r) :
    (univ.filter fun b ↦ project g b = a).card ≤ 2 ^ s := by
  classical
  let B := (univ.image g)ᶜ
  have hb : B.card = s := by simp [B, card_compl, card_image_of_injective _ g.injective]
  let tail (x : Input (r + s)) := fun i : B ↦ x.2 i
  have he : (univ : Finset (B → Bit)).card = 2 ^ s := by simp [ZMod.card, hb]
  rw [← he]
  apply card_le_card_of_injOn tail (fun _ _ ↦ mem_univ _)
  intro x hx y hy heq
  have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hf := congrArg Prod.fst h
  refine Prod.ext hf ?_
  funext i
  by_cases hi : i ∈ univ.image g
  · obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact congrFun (congrArg Prod.snd h) k
  · exact congrFun heq ⟨i, mem_compl.mpr hi⟩

private def neighbors (r s : ℕ) (a b : Input (r + s)) : Prop :=
  ∃ f g : Fin r ↪o Fin (r + s), project f a = project g b

private theorem neighbor_bound (r s : ℕ) (a : Input (r + s))
    [DecidablePred (neighbors r s a)] :
    (univ.filter (neighbors r s a)).card ≤ (Nat.choose (r + s) s) ^ 2 * 2 ^ s := by
  classical
  let E := Fin r ↪o Fin (r + s)
  let F (p : E × E) := univ.filter fun b ↦ project p.2 b = project p.1 a
  have hu : univ.filter (neighbors r s a) ⊆ univ.biUnion F := by
    intro b hb
    obtain ⟨f, g, he⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨(f,g), mem_univ _, mem_filter.mpr ⟨mem_univ _, he.symm⟩⟩
  refine (card_le_card hu).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (2 ^ s) (fun p _ ↦ fiber_le p.2 (project p.1 a))).trans ?_
  rw [smul_eq_mul, card_univ, Fintype.card_prod, sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (embedding_card_le r s) (embedding_card_le r s))

theorem skipPairLaw_proof : skipPairLaw := by
  classical
  intro d S j s hj
  refine ⟨fun t ht h ↦ card_sq_le_skipPairs d S j s t ht h, ?_⟩
  obtain _ | r := j
  · omega
  let f (m : ℕ) : Input (r + s) := (d m, block d (r + s) (m + 1))
  have h := graph_bound S f (neighbors r s)
    (fun _ _ ⟨u,v,he⟩ ↦ ⟨v,u,he.symm⟩) _ (fun a ↦ neighbor_bound r s a)
  push_cast at h
  refine (pairCount_mono (Subset.rfl : S ⊆ S) ?_).trans (h.trans ?_)
  · rintro m _ n _ ⟨he,u,v,hu⟩
    exact ⟨u,v,Prod.ext he (funext hu)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [keptPairs_eq_sum]
  unfold pairCount
  refine sum_le_sum fun m _ ↦ Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  simp only [mem_filter] at hn
  obtain ⟨hn, he⟩ := hn
  refine mem_filter.mpr ⟨hn, ?_⟩
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact (congrArg Prod.fst he).symm
  · have hh := congrFun (congrArg Prod.snd he) (Fin.castAdd s k)
    simpa [f, block, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh.symm

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.skipPairLaw_proof
