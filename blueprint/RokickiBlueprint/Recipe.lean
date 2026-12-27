/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6 (Anthropic)
-/
import PILeanVerso

/-!
# The commands that reproduce a figure

PILean closes the page of a figure with the commands that build the site again. It names them after
the generator's program, and `lake exe vbp build` runs this project's generator with the program
`lean`, which is no target of the project. `withRecipe` puts the commands of this project there.
-/

open Lean Verso Doc Verso.Genre.Manual

namespace RokickiBlueprint.Recipe

/-- The figures folder of the site that `lake exe vbp build` writes. -/
def figures : String := "_out/site/html-multi/-verso-data/pilean-figures"

/-- The commands that build the site of `commit` again, check the figures against their manifest,
and check that the figures are what the build draws. -/
def commands (commit : Option String) : String :=
  "\n".intercalate <| (commit.map (s!"git checkout {·}")).toList ++ [
    "lake exe cache get",
    "lake exe vbp build",
    s!"lake exe pilean-verify {figures}",
    s!"lake lean BlueprintMain.lean -- --run BlueprintMain.lean --check-figures {figures}"]

/-- `html` with `text` as the content of every code block. -/
partial def replaceCode (text : String) : Html → Html
  | .element "pre" attrs _ => .element "pre" attrs (.element "code" #[] (.text text))
  | .element name attrs children => .element name attrs (replaceCode text children)
  | .seq parts => .seq (parts.map (replaceCode text))
  | html => html

/-- `html` with `text` as the commands of the section "How to reproduce". -/
partial def replace (text : String) : Html → Html
  | .element name attrs children =>
    if attrs.contains ("class", "pilean-page-reproduce") then
      replaceCode text (.element name attrs children)
    else .element name attrs (replace text children)
  | .seq parts => .seq (parts.map (replace text))
  | html => html

/-- `impls` with the commands of this project on the page of each figure. -/
def withRecipe (impls : ExtensionImpls) : ExtensionImpls :=
  let page := PILeanVerso.Block.figurePage.descr
  impls.insertBlock ``PILeanVerso.Block.figurePage { page with
    toHtml := page.toHtml.map fun render goI goB id data contents => do
      let html ← render goI goB id data contents
      let site ← (PILeanVerso.siteRef.get : IO _)
      return replace (commands (site.bind (·.provenance.commit))) html }

end RokickiBlueprint.Recipe
