/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Std

/-! # Two divisions by three with a common sign

The two tripled readings have fractional binary digits interleaved by
parity. Remainders move forwards. The comparison of fractional parts
moves backwards, including across arbitrarily long strings of ties.
-/

namespace RokickiConstant.CrossBase.Eighth

/-- The two comparison bits and the leading digit of the second reading. -/
structure Letter where
  r : Bool
  q : Bool
  p : Bool
  deriving BEq, Repr

/-- Integer parts of the two tripled readings. -/
structure State where
  k : Nat
  h : Nat

def parity (i : Nat) : Bool := decide (i % 2 = 1)

def flip (neg b : Bool) : Bool := if neg then !b else b

/-- Remainder after reading the next digit. -/
def step (k : Nat) (a : Bool) : Nat := (2 * k + a.toNat) % 3

def advance (d : State) (a b : Bool) : State := ⟨step d.k a, step d.h b⟩

/-- Strict lexicographic comparison with the comparison on the suffix given. -/
def back (a b future : Bool) : Bool := if a == b then future else b

/-- Reconstruct a letter at the specified parity. -/
def emit (d : State) (e b t : Bool) : Letter :=
  ⟨decide (d.k ≤ e.toNat), if d.k == d.h then t else decide (d.k < d.h),
    decide (3 ≤ 2 * d.h + b.toNat)⟩

/-- The local rules at the two outputs belonging to each input letter. -/
structure Machine (neg : Bool) (x : Nat → Letter) (d : Nat → State)
    (t : Nat → Bool) : Prop where
  range : ∀ i, (d i).k < 3 ∧ (d i).h < 3
  even : ∀ i,
    let a := flip neg (x i).q
    let b := flip neg (x i).r
    d (2 * i + 1) = advance (d (2 * i)) a b ∧
    t (2 * i) = back a b (t (2 * i + 1)) ∧
    x (2 * i) = emit (d (2 * i)) false b (t (2 * i))
  odd : ∀ i,
    let a := flip neg (x i).p
    let b := flip neg (parity i)
    d (2 * (i + 1)) = advance (d (2 * i + 1)) a b ∧
    t (2 * i + 1) = back a b (t (2 * (i + 1))) ∧
    x (2 * i + 1) = emit (d (2 * i + 1)) true b (t (2 * i + 1))

/-- Reconstruct the doubled window, given two initial remainders and one
comparison beyond the window. If the next right input bit is known,
include the next output too. Return the comparison at the start as well. -/
def grow (neg : Bool) (tailBit : Option Bool) :
    List Letter → Bool → State → Bool → Bool × List Letter
  | [], _, d, z => (z, tailBit.toList.map fun b ↦ emit d false b z)
  | x :: xs, e, d, z =>
    let a := flip neg x.q
    let b := flip neg x.r
    let c := flip neg x.p
    let f := flip neg e
    let m := advance d a b
    let rest := grow neg tailBit xs (!e) (advance m c f) z
    let u := back c f rest.1
    let v := back a b u
    (v, emit d false b v :: emit m true f u :: rest.2)

/-- Projection onto the first comparisons, including the first one
after a complete expansion. Only the left remainder is needed. -/
def project (neg : Bool) : List Letter → Nat → List Bool
  | [], k => [decide (k ≤ 0)]
  | x :: xs, k =>
    let m := step k (flip neg x.q)
    decide (k ≤ 0) :: decide (m ≤ 1) :: project neg xs (step m (flip neg x.p))

/-- Four local tests for windows of length eleven at multiples of eight. -/
def marker (xs : List Bool) : Bool :=
  decide (11 ≤ xs.length) &&
  (xs.take 9 == [false, false, false, true, false, true, false, true, false] ||
    xs.take 9 == [false, true, false, true, false, true, true, true, true] ||
    (xs.drop 1).take 9 == [true, false, false, false, false, false, false, false, false] ||
    (xs.drop 2).take 9 == [false, false, false, true, false, true, true, true, true])

/-- Test all even starting positions in a prefix. -/
def occurs : List Bool → Bool
  | a :: b :: xs => marker (a :: b :: xs.take 9) || occurs xs
  | _ => false

def bits := [false, true]

def states : List State :=
  [0, 1, 2].flatMap fun k ↦ [0, 1, 2].map fun h ↦ ⟨k, h⟩

def letters : List Letter :=
  bits.flatMap fun r ↦ bits.flatMap fun q ↦ bits.map fun p ↦ ⟨r, q, p⟩

/-- Enumerate consistent prefixes with fixed initial remainders. -/
def search (neg : Bool) (d : State) : Nat → List Letter → Bool
  | 0, w => occurs (w.map Letter.r)
  | n + 1, w => occurs (w.map Letter.r) || bits.all fun z ↦
    let v := (grow neg none w false d z).2
    !(v.take w.length == w) || search neg d n v

def starts (neg : Bool) : Bool :=
  states.all fun d ↦ letters.all fun a ↦ search neg d 6 [a]

/-- At an even start the first two comparisons cannot be true then false. -/
def windows (neg : Bool) : Bool :=
  letters.all fun a ↦ letters.all fun b ↦
    (a.r && !b.r) || bits.all fun c ↦ states.all fun d ↦ bits.all fun z ↦
      let v := (grow neg (some c) [a, b] false d z).2
      [0, 1, 2].all fun k ↦ !marker (project neg v k)

end RokickiConstant.CrossBase.Eighth
