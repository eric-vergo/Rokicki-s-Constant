/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Std

/-! # Finite word test for two coupled divisions by three

Run with `lean --run research/check-cross-base-eighth.lean`.
This checks a finite computation and does not prove the real-tail reduction.
-/

open Std

namespace Eighth

structure Letter where
  r : Nat
  q : Nat
  p : Nat
  deriving BEq, Hashable, Repr

abbrev Word := List Letter
abbrev Words := HashSet Word

/-- All two-letter inputs. -/
def seed : Words := Id.run do
  let mut w : Words := {}
  let ls := (List.range 8).map fun n ↦ Letter.mk (n / 4) (n / 2 % 2) (n % 2)
  for a in ls do
    for b in ls do w := w.insert [a, b]
  return w

/-- Two long divisions from left to right. The final comparison bit determines
comparisons before the next unequal pair, reconstructed from right to left. -/
def grow (w : Word) (neg parity initialK initialH final : Nat) : Word := Id.run do
  let mut k := initialK
  let mut h := initialH
  let mut e := parity
  let mut pending : List (Nat × Nat × Nat × Nat × Nat × Nat) := []
  for a in w do
    for j in [0, 1] do
      let left := ((if j = 0 then a.q else a.p) + neg) % 2
      let right := ((if j = 0 then a.r else e) + neg) % 2
      pending := (k, h, left, right, j, (2 * h + right) / 3) :: pending
      k := (2 * k + left) % 3
      h := (2 * h + right) % 3
    e := 1 - e
  let mut future := final
  let mut result := []
  for (a, b, left, right, j, p) in pending do
    if left ≠ right then future := if left < right then 1 else 0
    let q := if a = b then future else if a < b then 1 else 0
    result := Letter.mk (if a < j + 1 then 1 else 0) q p :: result
  return result

/-- At the origin the parent is the initial segment of its own expansion. -/
def expand (words : Words) (neg : Nat) (parities : List Nat) (origin : Bool) : Words := Id.run do
  let mut result : Words := {}
  for w in words do
    for e in parities do
      for k in [0:3] do
        for h in [0:3] do
          for tail in [0, 1] do
            let v := grow w neg e k h tail
            if !origin || v.take w.length == w then result := result.insert v
  return result

def check (neg : Nat) : IO Unit := do
  let mut starts := seed
  for _ in [0:5] do starts := expand starts neg [0] true
  let mut windows := expand seed neg [0, 1] false
  for _ in [0:2] do windows := expand windows neg [0] false
  let mut possible : HashSet (List Nat) := {}
  for w in windows do possible := possible.insert ((w.drop 2).map Letter.r)
  if starts.isEmpty || windows.isEmpty || possible.isEmpty then throw (IO.userError "Empty test")
  let mut latest := 0
  for w in starts do
    let r := w.map Letter.r
    if r.length ≠ 64 then throw (IO.userError "Wrong prefix length")
    let witness := [0, 8, 16, 24, 32, 40, 48].find? fun i ↦
      !possible.contains ((r.drop i).take 14)
    match witness with
    | none => throw (IO.userError s!"Surviving prefix {r}")
    | some i => latest := max latest i
  IO.println (s!"neg={neg} starts={starts.size} windows={windows.size} " ++
    s!"offsetWords={possible.size} latest={latest}")

end Eighth

def main : IO Unit := do
  Eighth.check 0
  Eighth.check 1
