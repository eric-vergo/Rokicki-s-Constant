/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridAlignedTargets

/-! # Charging a window to an edit or a preceding congruence failure -/

open Filter Real Finset
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

lemma recent_prefix {x : ℕ → ℕ} {j e : ℕ}
    (h : ∀ i, j-e ≤ i → i < j → x i ≡ primes i [MOD 2^e]) :
    code j x ≡ code j primes [MOD 2^e] := by
  apply Nat.ModEq.sum
  intro i hi
  rcases lt_or_ge i (j-e) with hl|hl
  · have hd := pow_dvd_pow (2:ℕ) (by omega : e ≤ j-1-i)
    exact (hd.mul_left (x i)).modEq_zero_nat.trans (hd.mul_left (primes i)).zero_modEq_nat
  exact (h i hl (mem_range.mp hi)).mul_right _

lemma window_bound {x : ℕ → ℕ} {u A : ℝ} {r : ℚ} {n j L q : ℕ}
    (hx : HasSum (term x) u) (hr : u-primeSeries = r) (ha : 0 < A) (hn : 0 < n)
    (hb : ∀ i ≥ n, primes i ≤ x i ∧ |(x i:ℝ)-primes i| ≤ A*log i)
    (hi : ∃ᶠ i in atTop, primes i < x i) (hj : n ≤ j) (hk : j+L ≤ 2*n)
    (hq : q ∣ 2^j) (hp : code j x ≡ code j primes [MOD q])
    (hz : ∀ i, j ≤ i → i < j+L → x i = primes i) :
    (q:ℝ)*2^L ≤ r.den*A*(log (2*n)+1) := by
  apply (finiteQuietLaw_proof x u hx r hr A ha j L q (by omega) hq hp
    (fun i hh ↦ hb i (hj.trans hh)) hi hz).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (log_le_log (by exact_mod_cast (show 0 < j+L by omega))
      (by exact_mod_cast hk)) _) (by positivity)

theorem windowChargeLaw_proof : windowChargeLaw := by
  intro x u hx r hr A ha n L e hn hb hi hX
  let E := (Ico n (2*n)).filter fun i ↦ x i ≠ primes i
  let B := (Ico n (2*n)).filter fun i ↦ ¬ x i ≡ primes i [MOD 2^e]
  let S := (range L ×ˢ E).image fun p ↦ p.2-p.1
  let T := (range e ×ˢ B).image fun p ↦ p.2+p.1+1
  have hs : Ico (n+e) (2*n-L) ⊆ S ∪ T := by
    intro j hj
    obtain ⟨hj,hk⟩ := mem_Ico.mp hj
    rw [mem_union]
    by_cases hz : ∀ i, j ≤ i → i < j+L → x i = primes i
    · right
      by_cases hp : ∀ i, j-e ≤ i → i < j → x i ≡ primes i [MOD 2^e]
      · have h := window_bound hx hr ha hn hb hi (by omega) (by omega)
          (pow_dvd_pow 2 (by omega : e ≤ j)) (recent_prefix hp) hz
        rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add] at h
        exact (hX.not_ge h).elim
      push Not at hp
      obtain ⟨i,hl,hu,hf⟩ := hp
      exact mem_image.mpr ⟨(j-i-1,i),mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Ico.mpr (by omega),hf⟩⟩,by dsimp; omega⟩
    · left
      push Not at hz
      obtain ⟨i,hl,hu,hf⟩ := hz
      exact mem_image.mpr ⟨(i-j,i),mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Ico.mpr (by omega),hf⟩⟩,by dsimp; omega⟩
  have hc := (card_le_card hs).trans ((card_union_le S T).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ico,card_product,card_product,card_range,card_range] at hc
  change n ≤ L*(E.card+1) + e*(B.card+1)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
  omega

end RokickiConstant.GapModel.MovingMod
