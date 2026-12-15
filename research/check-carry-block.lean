/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Std

/-! # Exact signed block sums on odd prime residues, indexed from three -/

namespace CarrySample

private def prime (n : Nat) : Bool :=
  n ≥ 2 && (List.range (Nat.sqrt n + 1)).all (fun d ↦ d < 2 || n % d != 0)

private def word (digits : Array Nat) (b L i : Nat) : Nat :=
  (List.range L).foldl (fun a k ↦ a*b + digits[i+k]!) 0

private def count (x : Array Nat) : Nat := Id.run do
  let mut sums : Std.HashMap Nat Nat := {}
  let mut hits := 0
  for w in [0:x.size] do
    if w > 0 then
      let v := w-1
      for u in [0:v] do
        let s := 2*(x[u]!+x[v]!)
        sums := sums.insert s (sums.getD s 0 + 1)
    for z in [w+1:x.size] do
      hits := hits + sums.getD (3*x[z]!+x[w]!) 0
  return hits

private def direct (x : Array Nat) : Nat := Id.run do
  let mut hits := 0
  for z in [0:x.size] do
    for w in [0:z] do
      for v in [0:w] do
        for u in [0:v] do
          if 3*x[z]!+x[w]! == 2*(x[u]!+x[v]!) then hits := hits+1
  return hits

def run : IO Unit := do
  let digits := (((List.range 2000).drop 3).filter prime).map (fun p ↦ (p%4)/2) |>.toArray
  unless 256+16-1 ≤ digits.size do throw (IO.userError "missing guard digits")
  for b in [2,4] do
    let fixture := [43,90,170,208].map (word digits b 12)
    let expected := if b == 2 then [1941,3989,1366,2516] else [1392913,5587217,1118484,4280592]
    unless fixture == expected do throw (IO.userError "fixture mismatch")
    let [u,v,w,z] := fixture | throw (IO.userError "fixture shape")
    if b == 2 then
      unless 2*(u+v) == 3*z+w+2946 do throw (IO.userError "binary residual")
      let sums := [u+w,w+z,u+z,v+w,u+v,v+z]
      unless (sums.zip sums.tail!).all (fun (a,b) ↦ a+575 ≤ b) do
        throw (IO.userError "pair separation")
    else
      unless 2*(u+v) == 3*z+w do throw (IO.userError "sparse residual")
    IO.println s!"base {b}, length 12, starts [43,90,170,208]: {fixture}"
    for L in [4:17] do
      let values := (Array.range 256).map (word digits b L)
      let small := values.extract 0 18
      unless direct small == count small do throw (IO.userError "enumeration mismatch")
      IO.println s!"{b} {L} {count values}"

end CarrySample

def main := CarrySample.run
