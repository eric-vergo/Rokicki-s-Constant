/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWord
import research.GapCoverCount

/-! # Wheel compression of consecutive signature words -/

open Finset
namespace RokickiConstant.GapCarry

private noncomputable def wheelOffsets (a i h : ℕ) (j : Fin h) :=
  a + primeOffset i (j.val+1)

private theorem wheel_mono (a i h : ℕ) : StrictMono (wheelOffsets a i h) := by
  intro j k hjk
  exact Nat.add_lt_add_left (offset_mono i (Nat.succ_lt_succ hjk)) a

private theorem wheel_decode {i n a h L : ℕ} (hi : L ≤ i) (hn : L ≤ n)
    (hs : pastLabel L i = pastLabel L n)
    (he : univ.image (wheelOffsets a i h) = univ.image (wheelOffsets a n h)) :
    signatureWord L 1 h i = signatureWord L 1 h n := by
  have hf := (wheel_mono a i h).range_inj_of_wellFoundedLT (wheel_mono a n h)
  have hu : wheelOffsets a i h = wheelOffsets a n h :=
    hf.mp (by simpa using congrArg (fun S : Finset ℕ ↦ (S:Set ℕ)) he)
  have ho (j : ℕ) (hj : j ≤ h) : primeOffset i j = primeOffset n j := by
    cases j with
    | zero => simp [primeOffset]
    | succ k => exact Nat.add_left_cancel (congrFun hu ⟨k,hj⟩)
  have hl (j : ℕ) (hj : j ≤ h) : pastLabel L (i+j) = pastLabel L (n+j) := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      have hv := pastLabel_succ (by omega : L ≤ i+j)
      have hw := pastLabel_succ (by omega : L ≤ n+j)
      have hg : blockNumerator (i+j) 1 = blockNumerator (n+j) 1 := by
        simp only [blockNumerator,mul_zero,zero_add]
        change allPrime (i+j+1)-allPrime (i+j) = allPrime (n+j+1)-allPrime (n+j)
        have hi' := offset_add i (j+1)
        have hn' := offset_add n (j+1)
        rw [← add_assoc] at hi' hn'
        have := offset_add i j
        have := offset_add n j
        have := ho (j+1) hj
        have := ho j (by omega)
        omega
      rw [ih (by omega),hg] at hv
      have eq := hv.trans hw.symm
      unfold Nat.ModEq pastLabel signature at eq
      rw [Nat.mod_mod,Nat.mod_mod] at eq
      rw [← add_assoc,← add_assoc]
      exact eq
  funext j
  simpa only [signatureWord,one_mul] using hl j.val (Nat.le_of_lt_succ j.isLt)

private theorem wheel_count {L h P H a : ℕ} (hp : 0 < P) {I : Finset ℕ}
    (hi : ∀ i ∈ I, L ≤ i) (hn : ∀ i ∈ I, P < i)
    (ha : ∀ i ∈ I, allPrime i % P = a) (hb : ∀ i ∈ I, primeOffset i h ≤ H) :
    (I.image (signatureWord L 1 h)).card ≤ 2^L*(P.totient*(H/P+1)).choose h := by
  let S := (Ico (a+1) (a+1+H)).filter P.Coprime
  have hs : S.card ≤ P.totient*(H/P+1) := Nat.Ico_filter_coprime_le _ _ hp.ne'
  have ht : (range (2^L) ×ˢ powersetCard h S).card ≤ 2^L*(P.totient*(H/P+1)).choose h := by
    rw [card_product,card_range,card_powersetCard]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hs)
  refine le_trans (image_count_by_code I _ (fun i ↦ (pastLabel L i,univ.image (wheelOffsets a i h)))
    ?_ ?_) ht
  · intro i hu
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < 2^L)),
      mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ (wheel_mono a i h).injective,
        card_univ,Fintype.card_fin]⟩⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have hj := (offset_mono i).monotone (show j.val+1 ≤ h from j.isLt)
    have h₁ := offset_mono i (show 0 < j.val+1 by omega)
    rw [show primeOffset i 0 = 0 by simp [primeOffset]] at h₁
    unfold wheelOffsets
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by have := hb i hu; omega⟩,?_⟩
    have he : a+primeOffset i (j.val+1)+P*(allPrime i/P) = allPrime (i+(j.val+1)) := by
      rw [add_right_comm,← ha i hu,Nat.mod_add_div,offset_add]
    rw [← Nat.coprime_add_mul_left_right _ _ (allPrime i/P),he]
    have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hz : P < allPrime (i+(j.val+1)) :=
      (hn i hu).trans_le ((Nat.le_add_right _ _).trans (hm.id_le _))
    exact ((Nat.prime_nth_prime _).coprime_iff_not_dvd.mpr
      (fun hd ↦ not_le.mpr hz (Nat.le_of_dvd hp hd))).symm
  · intro i hu j hv he
    exact wheel_decode (hi i hu) (hi j hv) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem primeOffset_sum (N h : ℕ) (hh : h ≤ N) :
    ∑ i ∈ Ico N (2*N), primeOffset i h ≤ h * allPrime (3*N) := by
  have he : (∑ i ∈ Ico N (2*N), allPrime i) +
      (∑ i ∈ Ico N (2*N), primeOffset i h) = ∑ i ∈ Ico (N+h) (2*N+h), allPrime i := by
    rw [← sum_add_distrib,← sum_Ico_add']
    exact sum_congr rfl fun i _ ↦ offset_add i h
  have ht (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      (∑ i ∈ Ico a b, allPrime i) + (∑ i ∈ Ico b c, allPrime i) =
      ∑ i ∈ Ico a c, allPrime i := sum_Ico_consecutive allPrime hab hbc
  have hu : ∑ i ∈ Ico (2*N) (2*N+h), allPrime i ≤ h*allPrime (3*N) := by
    have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    refine (sum_le_sum fun i hi ↦ hm.monotone (by have := mem_Ico.mp hi; omega : i ≤ 3*N)).trans_eq ?_
    rw [sum_const,smul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
  have := ht N (2*N) (2*N+h) (by omega) (by omega)
  have := ht N (N+h) (2*N+h) (by omega) (by omega)
  omega

theorem wheelWordLaw_proof : wheelWordLaw := by
  intro N L h P H hl hh hp hn
  let D := Ico N (2*N-h)
  let I := D.filter fun i ↦ primeOffset i h ≤ H
  have hi (i) (hx : i ∈ I) : N ≤ i ∧ i+h < 2*N := by
    have := mem_Ico.mp (mem_filter.mp hx).1
    omega
  refine ⟨I,fun i hx ↦ mem_Ico.mpr ⟨(hi i hx).1,by have := hi i hx; omega⟩,
    fun i hx ↦ (hi i hx).2,?_,?_⟩
  · have hv : (D \ I).card * (H+1) ≤ h*allPrime (3*N) := by
      rw [← smul_eq_mul,← sum_const]
      have hd : D \ I ⊆ Ico N (2*N) :=
        sdiff_subset.trans (Ico_subset_Ico le_rfl (by omega))
      refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset hd).trans (primeOffset_sum N h hh))
      intro i hu
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hu
      exact Nat.lt_of_not_ge fun h ↦ hy (mem_filter.mpr ⟨hx,h⟩)
    have he : N-I.card = h+(D \ I).card := by
      have hu : I ⊆ D := filter_subset _ _
      rw [card_sdiff_of_subset hu]
      have ht := card_le_card hu
      rw [show D.card = N-h by unfold D; rw [Nat.card_Ico]; omega] at ht ⊢
      omega
    rw [he,add_mul]
    exact Nat.add_le_add_left hv _
  · have hx : ((I.image (signatureWord L 1 h)).card:ℝ) ≤
        (range P).card * ((2^L*(P.totient*(H/P+1)).choose h : ℕ):ℝ) := by
      refine image_cover_bound I (range P) _ (fun i a ↦ allPrime i % P = a)
        (fun i _ ↦ ⟨_,mem_range.mpr (Nat.mod_lt _ hp),rfl⟩) _ ?_
      intro a _
      have hu' : (((I.filter fun i ↦ allPrime i % P = a).image
          (signatureWord L 1 h)).card:ℝ) ≤ ((2^L*(P.totient*(H/P+1)).choose h : ℕ):ℝ) :=
        Nat.cast_le.mpr (wheel_count hp (fun i hu ↦ hl.trans (hi i (mem_filter.mp hu).1).1)
        (fun i hu ↦ hn.trans_le (hi i (mem_filter.mp hu).1).1)
        (fun i hu ↦ (mem_filter.mp hu).2)
        (fun i hu ↦ (mem_filter.mp (mem_filter.mp hu).1).2))
      convert hu' using 1
      congr 4
    rw [card_range] at hx
    exact_mod_cast hx

end RokickiConstant.GapCarry
