/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankTargets
import research.GapPacketCode

/-! # Decoding successive prime offsets from a short rank word -/

open Finset
namespace RokickiConstant.GapCarry

private theorem split_initial (n L : ℕ) :
    blockNumerator n (L+1) = 2^L * blockNumerator n 1 + blockNumerator (n+1) L := by
  induction L with
  | zero => simp [blockNumerator]
  | succ L ih =>
    rw [blockNumerator,ih,pow_succ]
    conv_rhs => rhs; rw [blockNumerator]
    rw [show n+(L+1)=n+1+L by omega]
    ring

theorem pastLabel_succ {L i : ℕ} (hi : L ≤ i) :
    pastLabel L (i+1) ≡ 2*pastLabel L i + blockNumerator i 1 [MOD 2^L] := by
  have he := split_initial (i-L) L
  rw [blockNumerator,Nat.sub_add_cancel hi] at he
  have hg : blockNumerator i 1 = allPrime (i+1)-allPrime i := by simp [blockNumerator,allPrime]
  unfold pastLabel signature Nat.ModEq
  rw [show i+1-L=i-L+1 by omega, Nat.mod_mod,hg]
  change _ = (2*(_ % _) + (Nat.nth Nat.Prime (i+1)-Nat.nth Nat.Prime i)) % _
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, he, Nat.mul_add_mod]

private noncomputable def gapQuot (L i : ℕ) := blockNumerator i 1 / 2^L

private theorem gap_recover {L i j : ℕ} (hi : L ≤ i) (hj : L ≤ j)
    (he : pastLabel L i = pastLabel L j) (hn : pastLabel L (i+1) = pastLabel L (j+1))
    (hq : gapQuot L i = gapQuot L j) : blockNumerator i 1 = blockNumerator j 1 := by
  have hx := pastLabel_succ hi
  rw [he,hn] at hx
  have hy := Nat.ModEq.add_left_cancel' _ (hx.symm.trans (pastLabel_succ hj))
  unfold Nat.ModEq at hy
  unfold gapQuot at hq
  calc
    _ = _ := (Nat.mod_add_div (blockNumerator i 1) (2^L)).symm
    _ = _ := by rw [hy,hq,Nat.mod_add_div]

private noncomputable def rankWord (t L h : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    ℕ × (Fin (h+1) → ℕ) × (Fin h → ℕ) :=
  (i%t,fun j ↦ f (i+j.val),fun j ↦ gapQuot L (i+j.val))

private theorem word_recovers {N L t h i n : ℕ} {f : ℕ → ℕ}
    (hf : signatureCode N L t f) (hl : L ≤ N)
    (hi : N ≤ i) (hi' : i+h < 2*N) (hn : N ≤ n) (hn' : n+h < 2*N)
    (hw : rankWord t L h f i = rankWord t L h f n) :
    packetTuple h i = packetTuple h n := by
  have hp : i ≡ n [MOD t] := congrArg Prod.fst hw
  have hs (j : ℕ) (hj : j ≤ h) : pastLabel L (i+j) = pastLabel L (n+j) :=
    hf _ (mem_Ico.mpr ⟨by omega,by omega⟩) _ (mem_Ico.mpr ⟨by omega,by omega⟩)
      (hp.add_right j) (congrFun (congrArg (fun z ↦ z.2.1) hw) ⟨j,by omega⟩)
  have hu (j : ℕ) (hj : j ≤ h) : primeOffset i j = primeOffset n j := by
    induction j with
    | zero => simp [primeOffset]
    | succ j ih =>
      have hx := ih (by omega)
      have ha := hs (j+1) hj
      rw [← add_assoc,← add_assoc] at ha
      have hg := gap_recover (by omega) (by omega) (hs j (by omega)) ha
        (congrFun (congrArg (fun z ↦ z.2.2) hw) ⟨j,hj⟩)
      simp only [blockNumerator,mul_zero,zero_add] at hg
      change allPrime (i+j+1)-allPrime (i+j) = allPrime (n+j+1)-allPrime (n+j) at hg
      have hi₀ := offset_add i (j+1)
      have hn₀ := offset_add n (j+1)
      rw [← add_assoc] at hi₀ hn₀
      have hi₁ := offset_add i j
      have hn₁ := offset_add n j
      have hi₂ := offset_mono i (show j < j+1 by omega)
      have hn₂ := offset_mono n (show j < j+1 by omega)
      change primeOffset i (j+1) = primeOffset n (j+1)
      omega
  exact image_congr fun j hj ↦ hu j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem rank_tuple_count {N L t h K M : ℕ} {f : ℕ → ℕ} (hf : signatureCode N L t f)
    (ht : 0 < t) (hl : L ≤ N) {I : Finset ℕ} (hi : I ⊆ Ico N (2*N))
    (hh : ∀ i ∈ I, i+h < 2*N)
    (hb : ∀ i ∈ I, primeOffset i h < K*2^L)
    (hm : ∀ i ∈ I, ∀ j ≤ h, f (i+j) < M) :
    (I.image (packetTuple h)).card ≤ t * (M^(h+1)*K^h) := by
  classical
  let T := I.image (packetTuple h)
  let g (u : Finset ℕ) := if hu : u ∈ T then (mem_image.mp hu).choose else 0
  have hg (u) (hu : u ∈ T) : g u ∈ I ∧ packetTuple h (g u) = u := by
    simpa only [g,hu,dite_true] using (mem_image.mp hu).choose_spec
  let A := Fintype.piFinset fun _ : Fin (h+1) ↦ range M
  let B := Fintype.piFinset fun _ : Fin h ↦ range K
  have hw : (range t ×ˢ (A ×ˢ B)).card = t * (M^(h+1)*K^h) := by
    simp [A,B,Fintype.card_piFinset]
  rw [← hw]
  refine card_le_card_of_injOn (fun u ↦ rankWord t L h f (g u)) ?_ ?_
  · intro u hu
    have hu' := (hg u hu).1
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht),mem_product.mpr ⟨?_,?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr
        (hm _ hu' _ (Nat.le_of_lt_succ j.isLt))
    refine Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^L)).mpr ?_)
    have ht' := (offset_mono (g u)).monotone (show j.val+1 ≤ h from j.isLt)
    have hg' := offset_add (g u) (j.val+1)
    rw [← add_assoc] at hg'
    have hv := offset_add (g u) j.val
    have hx := hb _ hu'
    simp only [blockNumerator,mul_zero,zero_add]
    change allPrime (g u+j.val+1)-allPrime (g u+j.val) < K*2^L
    omega
  · intro u hu v hv he
    obtain ⟨hu',heu⟩ := hg u hu
    obtain ⟨hv',hev⟩ := hg v hv
    exact heu.symm.trans ((word_recovers hf hl (mem_Ico.mp (hi hu')).1 (hh _ hu')
      (mem_Ico.mp (hi hv')).1 (hh _ hv') he).trans hev)

end RokickiConstant.GapCarry
