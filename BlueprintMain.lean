/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import VersoBlueprint.PreviewManifest
import PILeanVerso
import RokickiBlueprint
import RokickiBlueprint.Recipe

/-!
Generator entry point for the Verso blueprint. `lake exe vbp build` discovers this file and runs it;
see `blueprint/README.md`.
-/

open Verso Doc
open Verso.Genre Manual

/-- Render the registered illustrations and build the blueprint with preview data. -/
def main (args : List String) : IO UInt32 :=
  PILeanVerso.withFigures (%doc RokickiBlueprint) Pictures.table args fun doc args =>
    Informal.PreviewManifest.blueprintMainWithPreviewData doc args
      (extensionImpls := RokickiBlueprint.Recipe.withRecipe extension_impls%)
      (sideBySide := true)
      (sidebar? := some { links := #[
        { label := "GitHub", href := "https://github.com/eric-vergo/Rokicki-s-Constant" }] })
