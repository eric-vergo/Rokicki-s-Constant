/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Std

/-! # Diagnostic for periods dividing sixteen times an odd number

Run with `lean --run research/check-cross-base-sixteenth.lean`.
This enumerates windows for two possible machines. It neither proves
coverage in the kernel nor derives the machines from the prime readings.
-/

open Std

namespace Sixteenth

/-- The threshold comparison and up to two pairs of wrap and leading bits. -/
structure Letter where
  r : Nat
  q : Nat
  p : Nat
  u : Nat
  v : Nat
  deriving BEq, Hashable, Repr

abbrev Word := List Letter
abbrev Words := HashSet Word

def seed (threeRows : Bool) : Words := Id.run do
  let mut w : Words := {}
  for i in [0:32] do
    if threeRows || i % 4 == 0 then
      w := w.insert [⟨i / 16, i / 8 % 2, i / 4 % 2, i / 2 % 2, i % 2⟩]
  return w

def cmp (a b t : Nat) : Nat := if a == b then t else if a < b then 1 else 0

/-- The left division receives q,p. The final division receives r,parity.
With three rows the middle division receives u,v. -/
def grow (threeRows : Bool) (w : Word)
    (neg parity initialK initialH initialG finalF finalB : Nat) : Word := Id.run do
  let mut k := initialK
  let mut h := initialH
  let mut g := initialG
  let mut e := parity
  let mut pending : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := []
  for x in w do
    for j in [0, 1] do
      let a := ((if j == 0 then x.q else x.p) + neg) % 2
      let c := ((if j == 0 then x.r else e) + neg) % 2
      let b := if threeRows then ((if j == 0 then x.u else x.v) + neg) % 2 else c
      pending := (k, h, g, a, b, c, j) :: pending
      k := (2 * k + a) % 3
      h := (2 * h + b) % 3
      g := (2 * g + c) % 3
    e := 1 - e
  let mut f := finalF
  let mut z := finalB
  let mut result := []
  for (i, d, l, a, b, c, j) in pending do
    f := cmp a b f
    z := cmp a c z
    result := Letter.mk (if i ≤ j then 1 else 0) (cmp i d f) ((2 * d + b) / 3)
      (if threeRows then cmp i l z else 0) (if threeRows then (2 * l + c) / 3 else 0) :: result
  return result

def expand (threeRows : Bool) (words : Words) (s : Nat) (es : List Nat)
    (origin : Bool) : Words := Id.run do
  let mut result : Words := {}
  for w in words do
    for e in es do
      for k in [0:3] do
        for h in [0:3] do
          for g in [0:(if threeRows then 3 else 1)] do
            for f in [0, 1] do
              for z in [0:(if threeRows then 2 else 1)] do
                let v := grow threeRows w s e k h g f z
                if !origin || v.take w.length == w then result := result.insert v
  return result

/-- Only q,p feed the final left remainder, which determines the next r bits.
Dropping the last row here saves enumerating identical projections. -/
def projected (words : Words) (s : Nat) : Words := Id.run do
  let mut result : Words := {}
  let mut inputs : Words := {}
  for w in words do inputs := inputs.insert (w.map fun x ↦ ⟨0, x.q, x.p, x.u, x.v⟩)
  for w in inputs do
    for k in [0:3] do
      for h in [0:3] do
        for z in [0, 1] do
          let v := grow true w s 0 k h 0 z 0
          result := result.insert (v.map fun x ↦ ⟨0, x.q, x.p, 0, 0⟩)
  return result

def check (threeRows : Bool) (s : Nat) : IO Unit := do
  let mut starts := seed threeRows
  for _ in [0:(if threeRows then 7 else 9)] do
    starts := expand threeRows starts s [0] true
  let first := expand threeRows (seed threeRows) s [0, 1] false
  let second := expand threeRows first s [0] false
  let stride := if threeRows then 2 else 8
  let width := if threeRows then 12 else 16
  let len := if threeRows then 128 else 512
  let project := fun w : Word ↦
    if threeRows then (w.take width).map fun x ↦ Letter.mk x.r 0 0 0 0 else w.take width
  let mut possible : Words := {}
  if threeRows then
    for w in projected second s do
      for k in [0:3] do
        possible := possible.insert (project (grow true w s 0 k 0 0 0 0))
  else
    let third := expand false second s [0] false
    possible := expand false third s [0] false
  if starts.isEmpty || possible.isEmpty then throw (IO.userError "Empty set")
  let mut latest := 0
  for w in starts do
    if w.length ≠ len then throw (IO.userError "Wrong prefix length")
    let some j := (List.range ((len - width) / stride + 1)).find? (fun j ↦
      !possible.contains (project (w.drop (stride * j)))) |
      throw (IO.userError s!"Surviving prefix {repr w}")
    latest := max latest (stride * j + width)
  IO.println (s!"rows={if threeRows then 3 else 2} neg={s} starts={starts.size} " ++
    s!"windows={possible.size} latestEnd={latest}")

end Sixteenth

def main : IO Unit := do
  for rows in [false, true] do
    for s in [0, 1] do Sixteenth.check rows s
