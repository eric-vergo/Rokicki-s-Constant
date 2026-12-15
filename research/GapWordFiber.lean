/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapBlockEntropyTargets
import research.GapTailDecode
import research.GapPacketUniform

/-! # Fixed prime tail words determine all internal offsets -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem word_tuple {i n h : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n)
    (hw : tailWord (h+1) i = tailWord (h+1) n) : packetTuple h i = packetTuple h n := by
  have hv (j : ℕ) (hj : j ≤ h) : ⌊gapTail (i+j)⌋₊ = ⌊gapTail (n+j)⌋₊ :=
    congrFun hw ⟨j,Nat.lt_succ_of_le hj⟩
  have hu (j : ℕ) (hj : j ≤ h) : primeOffset i j = primeOffset n j := by
    induction j with
    | zero => simp [primeOffset]
    | succ j ih =>
      have hx := ih (by omega)
      have ha := twice_floor_tail (show 1 ≤ i+j by omega)
      have hb := twice_floor_tail (show 1 ≤ n+j by omega)
      have hv' : ⌊gapTail (i+j+1)⌋₊ = ⌊gapTail (n+j+1)⌋₊ := hv (j+1) hj
      rw [hv j (by omega),hv'] at ha
      have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have h₁ := hm (show i+j < i+j+1 by omega)
      have h₂ := hm (show n+j < n+j+1 by omega)
      change 2*_ = allPrime (i+j+1) - allPrime (i+j) + 2*_ at ha
      change 2*_ = allPrime (n+j+1) - allPrime (n+j) + 2*_ at hb
      have he : allPrime (i+j+1)-allPrime (i+j) = allPrime (n+j+1)-allPrime (n+j) := by
        omega
      change primeOffset i (j+1) = primeOffset n (j+1)
      have hi' := offset_add i (j+1)
      have hn' := offset_add n (j+1)
      rw [← add_assoc] at hi' hn'
      have := offset_add i j
      have := offset_add n j
      omega
  exact image_congr fun j hj ↦ hu j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem word_fiber_bound (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ I ⊆ Ico N (2*N),
      (∀ i ∈ I, i+h < 2*N) ∧ (1-ε)*N ≤ (I.card:ℝ) ∧
      ∀ i ∈ I, (((I.filter fun j ↦ tailWord (h+1) j = tailWord (h+1) i).card:ℝ) *
        log N^h) ≤ C*N := by
  classical
  have he : 0 < ε/3 := by positivity
  obtain ⟨K,hK,hb⟩ := wide_packet_rare h he
  obtain ⟨R,hR,hu⟩ := uncontrolled_rare h hK he
  obtain ⟨C,hC,hv⟩ := controlled_tuple_count h
  have hr := zero_lt_one.trans_le hR
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he
  refine ⟨C*R^((h+1)^2),by positivity,?_⟩
  filter_upwards [hb,hu,hv,ht.eventually_ge_atTop h,eventually_gt_atTop 1] with N hb' hu' hv' hh hn
  let D := Ico N (2*N)
  let H := ⌊K*log N⌋₊
  let B := D.filter fun i ↦ H < primeOffset i h
  let U := D.filter fun i ↦ ¬controlled h H R i
  let E := Ico (2*N-h) (2*N)
  let I := D \ (B ∪ U ∪ E)
  have hi : I ⊆ D := sdiff_subset
  have hm : (1-ε)*N ≤ (I.card:ℝ) := by
    have hf : E.card ≤ h := by rw [Nat.card_Ico]; omega
    have ha : N ≤ I.card + (B.card + U.card + h) := by
      have hl : D ⊆ I ∪ (B ∪ U ∪ E) := by
        intro i hx
        by_cases h : i ∈ B ∪ U ∪ E
        · exact mem_union.mpr (Or.inr h)
        exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
      rw [show N = D.card by simp [D,show 2*N-N=N by omega]]
      exact (card_le_card hl).trans ((card_union_le ..).trans
        (add_le_add le_rfl ((card_union_le ..).trans (add_le_add (card_union_le ..) hf))))
    have ha' : (N:ℝ) ≤ I.card + ((B.card:ℝ)+U.card+h) := by exact_mod_cast ha
    change (B.card:ℝ) ≤ ε/3*N at hb'
    change (U.card:ℝ) ≤ ε/3*N at hu'
    change (h:ℝ) ≤ ε/3*N at hh
    linarith
  refine ⟨I,hi,?_,hm,?_⟩
  · intro i hx
    have hl := (mem_Ico.mp (hi hx)).2
    have he : i ∉ E := fun hy ↦ (mem_sdiff.mp hx).2 (mem_union.mpr (Or.inr hy))
    simp only [E,mem_Ico] at he
    omega
  intro i hx
  let A := I.filter fun j ↦ tailWord (h+1) j = tailWord (h+1) i
  have hb'' (j) (hj : j ∈ A) : primeOffset j h ≤ H ∧ controlled h H R j := by
    have ht := (mem_filter.mp hj).1
    have hz := (mem_sdiff.mp ht).2
    simp only [mem_union,B,U,mem_filter,hi ht,true_and,not_or,not_lt,not_not] at hz
    exact hz.1
  have he : A.image (packetTuple h) = {packetTuple h i} := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      have := (mem_Ico.mp (hi (mem_filter.mp hj).1)).1
      have := (mem_Ico.mp (hi hx)).1
      exact mem_singleton.mpr (word_tuple (by omega) (by omega) (mem_filter.mp hj).2)
    · intro hu
      rw [mem_singleton.mp hu]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have hs := hv' H R hR A ((filter_subset _ _).trans hi)
    (fun j hj ↦ (hb'' j hj).1) (fun j hj ↦ (hb'' j hj).2)
  rw [he,card_singleton,Nat.cast_one,one_mul] at hs
  exact hs.trans_eq (by ring)

end RokickiConstant.GapCarry
