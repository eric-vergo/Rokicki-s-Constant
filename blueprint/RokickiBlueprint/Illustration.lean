/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI), Claude Opus 5.5
-/
import VersoManual

/-!
# Mathematical illustrations

Each illustration is a display with its explanation below it, in reading order. Verso renders
both paragraphs so the math and the references use the same machinery as the rest of the page.
-/

open Verso Genre Manual
open Verso.Doc.Elab

namespace RokickiBlueprint

block_extension Block.illustration where
  traverse := fun _ _ _ => pure none
  toTeX := some fun _ go _ _ blocks => blocks.mapM go
  toHtml :=
    open Verso.Output.Html in
    some fun _ go _ _ blocks => do
      pure <| html%{
        <div class="rok-illustration"><div>{← blocks.mapM go}</div></div>
      }
  extraCss := [r#"
@media screen {
  @scope (html:has(meta[name="verso-blueprint-default-style"][content="sbs"]):not(
    [data-bp-style]:not([data-bp-style="sbs"])
  ) main) {
    .rok-illustration {
      max-width: var(--bp-sbs-measure, 48rem);
      margin-inline: auto;
    }

    section > .rok-illustration {
      font-family: var(--verso-text-font-family);
      font-size: var(--bp-sbs-text-size);
    }
  }
}
"#]

/-- A display followed by its explanation in the blueprint. -/
@[directive]
meta def illustration : DirectiveExpanderOf Unit
  | (), blocks => do
    unless blocks.size == 2 do
      throwError "Expected a display and an explanation separated by a blank line"
    let body ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.illustration #[$[$body],*])

end RokickiBlueprint
