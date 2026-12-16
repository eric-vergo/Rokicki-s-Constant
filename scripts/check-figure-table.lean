/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import RokickiBlueprint.Figures

/-!
Build `RokickiBlueprint.Figures`, then run `lake env lean --run scripts/check-figure-table.lean`
to check the figure metadata in the interpreted environment used by the blueprint generator.
-/

/-- Check that the imported module registered the page data for the continuation diagram. -/
def main : IO Unit := do
  match ← Pictures.table.displayData true with
  | .error reason => throw <| IO.userError reason
  | .ok (pages, _, omitted) =>
    unless !omitted && pages.contains "Pictures.domains" do
      throw <| IO.userError "Missing page data for the continuation diagram"
